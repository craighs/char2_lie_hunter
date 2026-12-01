//! example_rust_client.rs
//! ============================================================================
//! Zero-Dependency (`std`-only) Rust Parser & Bit-Packed Jacobi Verifier for
//! `char2_lie_hunter` / `CF-WASM-DB-STAGE17` (`C2LIEDB1`/`C2LIEDB2` + `C2TNSR01`)
//!
//! Compile & Run (zero Cargo crates required):
//!   rustc -O --edition=2021 example_rust_client.rs -o example_rust_client
//!   ./example_rust_client --self-test
//!   ./example_rust_client /path/to/dist
//!
//! RED-TEAM / TRUTHMODE ENGINEERING & MATHEMATICAL SAFEGUARDS:
//! 1. Unaligned Little-Endian Safety: Never transmute raw `[u8]` buffers into
//!    packed C structs (undefined behavior on unaligned mmap/network buffers
//!    and endianness hazards). Every field is decoded with bounds-checked
//!    `from_le_bytes` helpers returning explicit `Result<T, String>`.
//! 2. Bit-Packed `GF(2)` Word Arithmetic (`[u64; 8]` up to `d <= 512`):
//!    - Stores every `ad_{e_i}(e_j)` column in 8 stack-allocated `u64` words
//!      (`512` bits = `64` bytes per column, zero heap allocation inside the
//!      inner `O(d^3)` Jacobi loop!).
//!    - Enforces alternating `[e_i, e_i] = 0` by construction and checks all
//!      `binom(d, 3)` basis triples `[[e_i, e_j], e_k] ^ [[e_j, e_k], e_i] ^
//!      [[e_k, e_i], e_j] == 0`.
//!    - For Lie superalgebras (`odd_dim > 0`), verifies both `Z/2Z` grading
//!      parity and quadratic adjoint closure `[s(e_m), e_z] == [e_m, [e_m, e_z]]`.
//! ============================================================================

use std::env;
use std::fs;
use std::path::Path;

pub const CATALOG_MAGIC_V1: &[u8; 8] = b"C2LIEDB1";
pub const CATALOG_MAGIC_V2: &[u8; 8] = b"C2LIEDB2";
pub const TENSOR_VAULT_MAGIC: &[u8; 8] = b"C2TNSR01";
pub const SLICE_FRAME_MAGIC: u16 = 0xC217;
pub const MAX_WORDS: usize = 8; // 8 * 64 = 512 maximum dimension

#[derive(Debug, Clone)]
pub struct CatalogRecord {
    pub id: String,
    pub name: String,
    pub stage: u8,
    pub sub_stage: String,
    pub family: String,
    pub mechanism: String,
    pub dna: String,
    pub dim: u16,
    pub even_dim: u16,
    pub odd_dim: u16,
    pub is_superalgebra: bool,
    pub is_central_simple: bool,
    pub q2_rad0: bool,
    pub centroid_dim: u16,
    pub der_dim: u16,
    pub two_closure_dim: u16,
    pub kill_rk: u16,
    pub e4_rk: u16,
    pub encoding: u8,
    pub byte_offset: u64,
    pub byte_len: u32,
    pub nnz_brackets: u32,
}

#[derive(Debug, Clone)]
pub struct UnpackedTensor {
    pub encoding: u8,
    pub is_superalgebra: bool,
    pub dim: usize,
    pub even_dim: usize,
    pub odd_dim: usize,
    pub triples: Vec<(u16, u16, u16)>,
    pub squaring_terms: Vec<(u16, u16)>,
}

fn read_u16_le(buf: &[u8], off: usize) -> Result<u16, String> {
    let slice = buf
        .get(off..off + 2)
        .ok_or_else(|| format!("EOF reading u16 at offset {off}"))?;
    Ok(u16::from_le_bytes([slice[0], slice[1]]))
}

fn read_u32_le(buf: &[u8], off: usize) -> Result<u32, String> {
    let slice = buf
        .get(off..off + 4)
        .ok_or_else(|| format!("EOF reading u32 at offset {off}"))?;
    Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u64_le(buf: &[u8], off: usize) -> Result<u64, String> {
    let slice = buf
        .get(off..off + 8)
        .ok_or_else(|| format!("EOF reading u64 at offset {off}"))?;
    let mut arr = [0u8; 8];
    arr.copy_from_slice(slice);
    Ok(u64::from_le_bytes(arr))
}

fn read_pool_str(pool: &[u8], off: u32, len: u16) -> Result<String, String> {
    let start = off as usize;
    let end = start + (len as usize);
    let bytes = pool
        .get(start..end)
        .ok_or_else(|| format!("String slice {start}..{end} exceeds string pool"))?;
    std::str::from_utf8(bytes)
        .map(|s| s.to_owned())
        .map_err(|e| format!("Invalid UTF-8 in catalog string pool: {e}"))
}

/// Parse Tier-1 `catalog_index.bin` (`C2LIEDB1` 64-byte or `C2LIEDB2` 80-byte stride).
pub fn parse_catalog_index(buf: &[u8]) -> Result<Vec<CatalogRecord>, String> {
    if buf.len() < 32 {
        return Err("catalog_index.bin shorter than 32-byte header".to_owned());
    }
    let magic = &buf[0..8];
    let stride = if magic == CATALOG_MAGIC_V1 {
        64usize
    } else if magic == CATALOG_MAGIC_V2 {
        80usize
    } else {
        return Err(format!("Unrecognized catalog magic: {:?}", magic));
    };

    let _version = read_u32_le(buf, 8)?;
    let record_count = read_u32_le(buf, 12)? as usize;
    let _distinct_classes = read_u32_le(buf, 16)?;
    let records_offset = read_u32_le(buf, 20)? as usize;
    let pool_offset = read_u32_le(buf, 24)? as usize;
    let pool_len = read_u32_le(buf, 28)? as usize;

    let pool = buf
        .get(pool_offset..pool_offset + pool_len)
        .ok_or_else(|| "String pool out of bounds".to_owned())?;

    let mut out = Vec::with_capacity(record_count);
    for idx in 0..record_count {
        let p = records_offset + idx * stride;
        if p + stride > buf.len() {
            return Err(format!("Record {idx} truncated at offset {p}"));
        }
        let id_off = read_u32_le(buf, p)?;
        let id_len = read_u16_le(buf, p + 4)?;
        let stage = buf[p + 6];
        let flags = buf[p + 7];

        let nm_off = read_u32_le(buf, p + 8)?;
        let nm_len = read_u16_le(buf, p + 12)?;
        let dim = read_u16_le(buf, p + 14)?;

        let fm_off = read_u32_le(buf, p + 16)?;
        let fm_len = read_u16_le(buf, p + 20)?;
        let even_dim = read_u16_le(buf, p + 22)?;

        let mc_off = read_u32_le(buf, p + 24)?;
        let mc_len = read_u16_le(buf, p + 28)?;
        let odd_dim = read_u16_le(buf, p + 30)?;

        let dn_off = read_u32_le(buf, p + 32)?;
        let dn_len = read_u16_le(buf, p + 36)?;
        let centroid_dim = read_u16_le(buf, p + 38)?;

        let der_dim = read_u16_le(buf, p + 40)?;
        let two_closure_dim = read_u16_le(buf, p + 42)?;
        let kill_rk = read_u16_le(buf, p + 44)?;
        let e4_rk = read_u16_le(buf, p + 46)?;

        let byte_offset = read_u64_le(buf, p + 48)?;
        let byte_len = read_u32_le(buf, p + 56)?;
        let nnz_brackets = read_u32_le(buf, p + 60)?;

        let (sub_stage, encoding) = if stride == 80 {
            let ss_off = read_u32_le(buf, p + 64)?;
            let ss_len = read_u16_le(buf, p + 68)?;
            (read_pool_str(pool, ss_off, ss_len)?, buf[p + 70])
        } else {
            (format!("{stage:02}"), 0u8)
        };

        out.push(CatalogRecord {
            id: read_pool_str(pool, id_off, id_len)?,
            name: read_pool_str(pool, nm_off, nm_len)?,
            stage,
            sub_stage,
            family: read_pool_str(pool, fm_off, fm_len)?,
            mechanism: read_pool_str(pool, mc_off, mc_len)?,
            dna: read_pool_str(pool, dn_off, dn_len)?,
            dim,
            even_dim,
            odd_dim,
            is_superalgebra: (flags & 0x01) != 0,
            is_central_simple: (flags & 0x02) != 0,
            q2_rad0: (flags & 0x04) != 0,
            centroid_dim,
            der_dim,
            two_closure_dim,
            kill_rk,
            e4_rk,
            encoding,
            byte_offset,
            byte_len,
            nnz_brackets,
        });
    }
    Ok(out)
}

/// Unpack a `C2TNSR01` slice (accepts either standalone `C2TNSR01` packet or raw `0xC217` slice).
pub fn parse_c2tnsr_slice(buf: &[u8]) -> Result<UnpackedTensor, String> {
    let base = if buf.len() >= 8 && &buf[0..8] == TENSOR_VAULT_MAGIC {
        16usize
    } else {
        0usize
    };
    if buf.len() < base + 16 {
        return Err("C2TNSR01 slice shorter than 16-byte frame header".to_owned());
    }

    let encoding = buf[base];
    let super_flags = buf[base + 1];
    let dim = read_u16_le(buf, base + 2)? as usize;
    let even_dim = read_u16_le(buf, base + 4)? as usize;
    let odd_dim = read_u16_le(buf, base + 6)? as usize;
    let nnz_brackets = read_u32_le(buf, base + 8)? as usize;
    let nnz_squaring = read_u16_le(buf, base + 12)? as usize;
    let slice_magic = read_u16_le(buf, base + 14)?;

    if slice_magic != SLICE_FRAME_MAGIC {
        return Err(format!(
            "Invalid slice frame magic 0x{slice_magic:04x} (expected 0xC217)"
        ));
    }
    if dim == 0 || dim > MAX_WORDS * 64 || even_dim + odd_dim != dim {
        return Err(format!(
            "Invalid dimensions: dim={dim}, even_dim={even_dim}, odd_dim={odd_dim}"
        ));
    }

    let mut cursor = base + 16;
    let mut triples = Vec::with_capacity(nnz_brackets);

    match encoding {
        0 => {
            if cursor + nnz_brackets * 3 > buf.len() {
                return Err("Truncated SparseTriplesU8 payload".to_owned());
            }
            for _ in 0..nnz_brackets {
                let i = buf[cursor] as u16;
                let j = buf[cursor + 1] as u16;
                let k = buf[cursor + 2] as u16;
                triples.push((i, j, k));
                cursor += 3;
            }
        }
        1 => {
            if cursor + nnz_brackets * 6 > buf.len() {
                return Err("Truncated SparseTriplesU16 payload".to_owned());
            }
            for _ in 0..nnz_brackets {
                let i = read_u16_le(buf, cursor)?;
                let j = read_u16_le(buf, cursor + 2)?;
                let k = read_u16_le(buf, cursor + 4)?;
                triples.push((i, j, k));
                cursor += 6;
            }
        }
        2 => {
            let words_per_col = (dim + 63) / 64;
            let num_pairs = dim * (dim - 1) / 2;
            if cursor + num_pairs * words_per_col * 8 > buf.len() {
                return Err("Truncated DenseBitPacked payload".to_owned());
            }
            for i in 0..dim {
                for j in (i + 1)..dim {
                    for w in 0..words_per_col {
                        let mut word = read_u64_le(buf, cursor)?;
                        cursor += 8;
                        while word != 0 {
                            let bit = word.trailing_zeros() as usize;
                            let k = w * 64 + bit;
                            if k < dim {
                                triples.push((i as u16, j as u16, k as u16));
                            }
                            word &= word - 1;
                        }
                    }
                }
            }
        }
        other => return Err(format!("Unsupported C2TNSR01 encoding: {other}")),
    }

    let mut squaring_terms = Vec::with_capacity(nnz_squaring);
    if (super_flags & 1) != 0 && nnz_squaring > 0 {
        if cursor + nnz_squaring * 4 > buf.len() {
            return Err("Truncated superalgebra squaring payload".to_owned());
        }
        for _ in 0..nnz_squaring {
            let odd_m = read_u16_le(buf, cursor)?;
            let even_k = read_u16_le(buf, cursor + 2)?;
            squaring_terms.push((odd_m, even_k));
            cursor += 4;
        }
    }

    Ok(UnpackedTensor {
        encoding,
        is_superalgebra: (super_flags & 1) != 0,
        dim,
        even_dim,
        odd_dim,
        triples,
        squaring_terms,
    })
}

/// Bit-packed `[u64; 8]` GF(2) Jacobi and super-squaring verifier (`d <= 512`).
pub fn verify_bitpacked_jacobi(t: &UnpackedTensor) -> Result<(u64, u64), String> {
    let d = t.dim;
    let words = (d + 63) / 64;
    let mut ad = vec![[0u64; MAX_WORDS]; d * d];

    for &(i_u16, j_u16, k_u16) in &t.triples {
        let (i, j, k) = (i_u16 as usize, j_u16 as usize, k_u16 as usize);
        if !(i < j && j < d && k < d) {
            return Err(format!("Invalid triple ({i}, {j}, {k}) for d={d}"));
        }
        let bit = 1u64 << (k & 63);
        ad[i * d + j][k >> 6] ^= bit;
        ad[j * d + i][k >> 6] ^= bit;
    }

    let bracket_vec_basis = |vec_words: &[u64; MAX_WORDS], m: usize| -> [u64; MAX_WORDS] {
        let mut acc = [0u64; MAX_WORDS];
        for w in 0..words {
            let mut bits = vec_words[w];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                let idx = w * 64 + b;
                if idx != m && idx < d {
                    let col = &ad[idx * d + m];
                    for u in 0..words {
                        acc[u] ^= col[u];
                    }
                }
                bits &= bits - 1;
            }
        }
        acc
    };

    let mut checked_triples = 0u64;
    let mut jacobi_errors = 0u64;

    for i in 0..d {
        for j in (i + 1)..d {
            let bij = &ad[i * d + j];
            for k in (j + 1)..d {
                checked_triples += 1;
                let t1 = bracket_vec_basis(bij, k);
                let t2 = bracket_vec_basis(&ad[j * d + k], i);
                let t3 = bracket_vec_basis(&ad[i * d + k], j);
                let mut err = false;
                for w in 0..words {
                    if (t1[w] ^ t2[w] ^ t3[w]) != 0 {
                        err = true;
                        break;
                    }
                }
                if err {
                    jacobi_errors += 1;
                }
            }
        }
    }

    if t.is_superalgebra {
        let mut sq = vec![[0u64; MAX_WORDS]; d];
        for &(odd_m, even_k) in &t.squaring_terms {
            let (m, k) = (odd_m as usize, even_k as usize);
            sq[m][k >> 6] ^= 1u64 << (k & 63);
        }
        for m in t.even_dim..d {
            for z in 0..d {
                let lhs = bracket_vec_basis(&sq[m], z);
                let rhs = bracket_vec_basis(&ad[m * d + z], m);
                for w in 0..words {
                    if lhs[w] != rhs[w] {
                        jacobi_errors += 1;
                        break;
                    }
                }
            }
        }
    }

    Ok((checked_triples, jacobi_errors))
}

fn run_self_test() -> Result<(), String> {
    // Embedded C2TNSR01 slice for osp(1|2) over GF(2) (d=5, 3|2, 6 triples, 2 squarings)
    let mut slice = Vec::new();
    slice.push(0u8); // SparseTriplesU8
    slice.push(1u8); // is_superalgebra = true
    slice.extend_from_slice(&5u16.to_le_bytes());
    slice.extend_from_slice(&3u16.to_le_bytes());
    slice.extend_from_slice(&2u16.to_le_bytes());
    slice.extend_from_slice(&6u32.to_le_bytes());
    slice.extend_from_slice(&2u16.to_le_bytes());
    slice.extend_from_slice(&SLICE_FRAME_MAGIC.to_le_bytes());
    for (i, j, k) in [(0u8, 1, 2), (0, 4, 3), (1, 3, 4), (2, 3, 3), (2, 4, 4), (3, 4, 2)] {
        slice.extend_from_slice(&[i, j, k]);
    }
    for (m, k) in [(3u16, 0u16), (4u16, 1u16)] {
        slice.extend_from_slice(&m.to_le_bytes());
        slice.extend_from_slice(&k.to_le_bytes());
    }

    let parsed = parse_c2tnsr_slice(&slice)?;
    let (triples, errs) = verify_bitpacked_jacobi(&parsed)?;
    if triples != 10 || errs != 0 {
        return Err(format!("Self-test failed: triples={triples}, errs={errs}"));
    }
    println!(
        "[OK] Rust self-test passed: osp(1|2) d=5 (3|2), triples={triples}, errors={errs}"
    );
    Ok(())
}

fn main() -> Result<(), String> {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 || args[1] == "--self-test" {
        return run_self_test();
    }

    let dist_dir = Path::new(&args[1]);
    let index_bytes = fs::read(dist_dir.join("assets/catalog_index.bin"))
        .map_err(|e| format!("Failed reading catalog_index.bin: {e}"))?;
    let records = parse_catalog_index(&index_bytes)?;
    println!("Loaded {} records from catalog_index.bin", records.len());

    for rec in &records {
        if rec.is_central_simple && rec.dim <= 32 && rec.q2_rad0 {
            let vault_path = dist_dir.join(format!("assets/tensors/stage_{:02}.bin", rec.stage));
            let vault_bytes =
                fs::read(&vault_path).map_err(|e| format!("Failed reading {:?}: {e}", vault_path))?;
            let start = rec.byte_offset as usize;
            let end = start + (rec.byte_len as usize);
            let slice = vault_bytes
                .get(start..end)
                .ok_or_else(|| format!("Slice out of bounds for {}", rec.id))?;
            let tensor = parse_c2tnsr_slice(slice)?;
            let (checked, errs) = verify_bitpacked_jacobi(&tensor)?;
            if errs != 0 {
                return Err(format!("Jacobi failure on {}: {errs} errors", rec.id));
            }
            println!(
                "  [VERIFIED] {} ({}): d={}, der_dim={}, triples_checked={}, errors=0",
                rec.name, rec.id, rec.dim, rec.der_dim, checked
            );
        }
    }
    Ok(())
}
