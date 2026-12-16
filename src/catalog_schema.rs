#![allow(dead_code)]
//! Binary schema and zero-dependency codec for the Cloudflare Pages Static Wasm Database
//! Subtask: CF-WASM-DB-STAGE17 (Stages 1-17, 1,300+ char-2 Lie algebras & superalgebras)

use std::io::{self, Read, Write};

pub const CATALOG_MAGIC: &[u8; 8] = b"C2LIEDB1";
pub const ALIAS_SECTION_MAGIC: &[u8; 8] = b"C2ALIAS1";
pub const TENSOR_MAGIC: &[u8; 8] = b"C2TNSR01";
pub const SCHEMA_VERSION: u32 = 1;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum TensorEncoding {
    /// No explicit basis brackets stored in JSON (metadata / procedural recipe only)
    ProceduralOnly = 0,
    /// Bit-packed dense adjoint rows for d <= 31: C(d, 2) rows of u32 bitmasks
    /// (plus d odd-squaring u32 masks if is_superalgebra == true)
    DenseBitPackedU32 = 1,
    /// Canonical sorted (i: u16, j: u16, k: u16) non-zero F_2 brackets [e_i, e_j] -> e_k
    /// For ordinary Lie algebras: i < j. For superalgebras: i <= j (where i == j encodes [x,x]).
    SparseTriplesU16 = 2,
}

impl TensorEncoding {
    pub fn from_u8(v: u8) -> Self {
        match v {
            1 => TensorEncoding::DenseBitPackedU32,
            2 => TensorEncoding::SparseTriplesU16,
            _ => TensorEncoding::ProceduralOnly,
        }
    }
}

#[derive(Debug, Clone)]
pub struct AlgebraMeta {
    pub id: String,
    pub source_file: String,
    pub stage: u8,
    pub sub_stage: String,
    pub dimension: u16,
    pub even_dim: u16,
    pub odd_dim: u16,
    pub is_superalgebra: bool,
    pub is_simple: bool,
    pub family: String,
    pub stratum_id: u16,
    pub derivation_dim: u16,
    pub h1_dim: u16,
    pub h2_dim: u16,
    pub h3_dim: u16,
    pub killing_radical_dim: u16,
    pub centroid_dim: u16,
    pub engel_spectrum_hash: u64,
    pub engel_summary: String,
    pub gl_f2_orbit_certified: bool,
    pub parent_id: String,
    pub extension_type: String,
    pub sha256: [u8; 32],
    pub stage_chunk_id: u8,
    pub byte_offset: u32,
    pub byte_len: u32,
    pub encoding: TensorEncoding,
    pub nnz_brackets: u32,
    pub aliases: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct CatalogIndex {
    pub version: u32,
    pub total_stages: u8,
    pub records: Vec<AlgebraMeta>,
}

#[derive(Debug, Clone)]
pub enum DecodedTensor {
    ProceduralOnly,
    DenseBitPackedU32 {
        dimension: u16,
        is_superalgebra: bool,
        /// Length = d * (d - 1) / 2 in lexicographical (i < j) order
        pair_masks: Vec<u32>,
        /// Length = d if is_superalgebra else 0 (encodes [e_i, e_i])
        square_masks: Vec<u32>,
    },
    SparseTriplesU16 {
        dimension: u16,
        is_superalgebra: bool,
        /// Canonical sorted triples (i, j, k) with c_{i,j}^k = 1 in F_2
        triples: Vec<(u16, u16, u16)>,
    },
}

// --- Low-level Little-Endian Binary Helpers ---

fn write_u8<W: Write>(w: &mut W, v: u8) -> io::Result<()> {
    w.write_all(&[v])
}

fn write_u16<W: Write>(w: &mut W, v: u16) -> io::Result<()> {
    w.write_all(&v.to_le_bytes())
}

fn write_u32<W: Write>(w: &mut W, v: u32) -> io::Result<()> {
    w.write_all(&v.to_le_bytes())
}

fn write_u64<W: Write>(w: &mut W, v: u64) -> io::Result<()> {
    w.write_all(&v.to_le_bytes())
}

fn write_str<W: Write>(w: &mut W, s: &str) -> io::Result<()> {
    let bytes = s.as_bytes();
    let len = bytes.len().min(u16::MAX as usize) as u16;
    write_u16(w, len)?;
    w.write_all(&bytes[..len as usize])
}

fn read_u8<R: Read>(r: &mut R) -> io::Result<u8> {
    let mut b = [0u8; 1];
    r.read_exact(&mut b)?;
    Ok(b[0])
}

fn read_u16<R: Read>(r: &mut R) -> io::Result<u16> {
    let mut b = [0u8; 2];
    r.read_exact(&mut b)?;
    Ok(u16::from_le_bytes(b))
}

fn read_u32<R: Read>(r: &mut R) -> io::Result<u32> {
    let mut b = [0u8; 4];
    r.read_exact(&mut b)?;
    Ok(u32::from_le_bytes(b))
}

fn read_u64<R: Read>(r: &mut R) -> io::Result<u64> {
    let mut b = [0u8; 8];
    r.read_exact(&mut b)?;
    Ok(u64::from_le_bytes(b))
}

fn read_str<R: Read>(r: &mut R) -> io::Result<String> {
    let len = read_u16(r)? as usize;
    let mut buf = vec![0u8; len];
    r.read_exact(&mut buf)?;
    Ok(String::from_utf8_lossy(&buf).into_owned())
}

impl CatalogIndex {
    pub fn write_to<W: Write>(&self, w: &mut W) -> io::Result<()> {
        w.write_all(CATALOG_MAGIC)?;
        write_u32(w, self.version)?;
        write_u8(w, self.total_stages)?;
        write_u32(w, self.records.len() as u32)?;

        for rec in &self.records {
            write_str(w, &rec.id)?;
            write_str(w, &rec.source_file)?;
            write_u8(w, rec.stage)?;
            write_str(w, &rec.sub_stage)?;
            write_u16(w, rec.dimension)?;
            write_u16(w, rec.even_dim)?;
            write_u16(w, rec.odd_dim)?;

            let mut flags = 0u8;
            if rec.is_superalgebra { flags |= 1 << 0; }
            if rec.is_simple { flags |= 1 << 1; }
            if rec.gl_f2_orbit_certified { flags |= 1 << 2; }
            write_u8(w, flags)?;

            write_str(w, &rec.family)?;
            write_u16(w, rec.stratum_id)?;
            write_u16(w, rec.derivation_dim)?;
            write_u16(w, rec.h1_dim)?;
            write_u16(w, rec.h2_dim)?;
            write_u16(w, rec.h3_dim)?;
            write_u16(w, rec.killing_radical_dim)?;
            write_u16(w, rec.centroid_dim)?;
            write_u64(w, rec.engel_spectrum_hash)?;
            write_str(w, &rec.engel_summary)?;
            write_str(w, &rec.parent_id)?;
            write_str(w, &rec.extension_type)?;
            w.write_all(&rec.sha256)?;
            write_u8(w, rec.stage_chunk_id)?;
            write_u32(w, rec.byte_offset)?;
            write_u32(w, rec.byte_len)?;
            write_u8(w, rec.encoding as u8)?;
            write_u32(w, rec.nnz_brackets)?;
        }

        // Backward-compatible trailing alias section within the unified catalog_index.bin
        w.write_all(ALIAS_SECTION_MAGIC)?;
        for rec in &self.records {
            let count = rec.aliases.len().min(u16::MAX as usize) as u16;
            write_u16(w, count)?;
            for alias in rec.aliases.iter().take(count as usize) {
                write_str(w, alias)?;
            }
        }
        Ok(())
    }

    pub fn read_from_slice(mut slice: &[u8]) -> io::Result<Self> {
        let mut magic = [0u8; 8];
        slice.read_exact(&mut magic)?;
        if &magic != CATALOG_MAGIC {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Invalid catalog_index.bin magic"));
        }
        let version = read_u32(&mut slice)?;
        let total_stages = read_u8(&mut slice)?;
        let count = read_u32(&mut slice)? as usize;

        let mut records = Vec::with_capacity(count);
        for _ in 0..count {
            let id = read_str(&mut slice)?;
            let source_file = read_str(&mut slice)?;
            let stage = read_u8(&mut slice)?;
            let sub_stage = read_str(&mut slice)?;
            let dimension = read_u16(&mut slice)?;
            let even_dim = read_u16(&mut slice)?;
            let odd_dim = read_u16(&mut slice)?;
            let flags = read_u8(&mut slice)?;
            let is_superalgebra = (flags & (1 << 0)) != 0;
            let is_simple = (flags & (1 << 1)) != 0;
            let gl_f2_orbit_certified = (flags & (1 << 2)) != 0;

            let family = read_str(&mut slice)?;
            let stratum_id = read_u16(&mut slice)?;
            let derivation_dim = read_u16(&mut slice)?;
            let h1_dim = read_u16(&mut slice)?;
            let h2_dim = read_u16(&mut slice)?;
            let h3_dim = read_u16(&mut slice)?;
            let killing_radical_dim = read_u16(&mut slice)?;
            let centroid_dim = read_u16(&mut slice)?;
            let engel_spectrum_hash = read_u64(&mut slice)?;
            let engel_summary = read_str(&mut slice)?;
            let parent_id = read_str(&mut slice)?;
            let extension_type = read_str(&mut slice)?;

            let mut sha256 = [0u8; 32];
            slice.read_exact(&mut sha256)?;
            let stage_chunk_id = read_u8(&mut slice)?;
            let byte_offset = read_u32(&mut slice)?;
            let byte_len = read_u32(&mut slice)?;
            let encoding = TensorEncoding::from_u8(read_u8(&mut slice)?);
            let nnz_brackets = read_u32(&mut slice)?;

            records.push(AlgebraMeta {
                id,
                source_file,
                stage,
                sub_stage,
                dimension,
                even_dim,
                odd_dim,
                is_superalgebra,
                is_simple,
                family,
                stratum_id,
                derivation_dim,
                h1_dim,
                h2_dim,
                h3_dim,
                killing_radical_dim,
                centroid_dim,
                engel_spectrum_hash,
                engel_summary,
                gl_f2_orbit_certified,
                parent_id,
                extension_type,
                sha256,
                stage_chunk_id,
                byte_offset,
                byte_len,
                encoding,
                nnz_brackets,
                aliases: Vec::new(),
            });
        }

        // Read optional trailing C2ALIAS1 section if present
        if slice.len() >= 8 && &slice[..8] == ALIAS_SECTION_MAGIC {
            slice = &slice[8..];
            for rec in &mut records {
                let alias_count = read_u16(&mut slice)? as usize;
                let mut aliases = Vec::with_capacity(alias_count);
                for _ in 0..alias_count {
                    aliases.push(read_str(&mut slice)?);
                }
                rec.aliases = aliases;
            }
        }

        Ok(CatalogIndex {
            version,
            total_stages,
            records,
        })
    }
}

/// Encode a canonical list of non-zero triples (i, j, k) into either DenseBitPackedU32 (d <= 31)
/// or SparseTriplesU16 (d >= 32), choosing the optimal representation.
pub fn encode_tensor_payload(
    dimension: u16,
    is_superalgebra: bool,
    triples: &[(u16, u16, u16)],
) -> (TensorEncoding, Vec<u8>) {
    if triples.is_empty() || dimension == 0 {
        return (TensorEncoding::ProceduralOnly, Vec::new());
    }

    let mut out = Vec::new();
    if dimension <= 31 {
        let d = dimension as usize;
        let num_pairs = d * (d.saturating_sub(1)) / 2;
        let mut pair_masks = vec![0u32; num_pairs];
        let mut square_masks = if is_superalgebra { vec![0u32; d] } else { Vec::new() };

        for &(i, j, k) in triples {
            let (u, v, w) = (i as usize, j as usize, k as usize);
            if u >= d || v >= d || w >= d {
                continue;
            }
            if u == v {
                if is_superalgebra {
                    square_masks[u] ^= 1u32 << w;
                }
            } else {
                let (a, b) = if u < v { (u, v) } else { (v, u) };
                // Lexicographical pair index for 0 <= a < b < d
                let idx = a * (2 * d - a - 1) / 2 + (b - a - 1);
                pair_masks[idx] ^= 1u32 << w;
            }
        }

        let _ = write_u16(&mut out, dimension);
        let _ = write_u8(&mut out, if is_superalgebra { 1 } else { 0 });
        let _ = write_u32(&mut out, pair_masks.len() as u32);
        for mask in &pair_masks {
            let _ = write_u32(&mut out, *mask);
        }
        for mask in &square_masks {
            let _ = write_u32(&mut out, *mask);
        }
        (TensorEncoding::DenseBitPackedU32, out)
    } else {
        let _ = write_u16(&mut out, dimension);
        let _ = write_u8(&mut out, if is_superalgebra { 1 } else { 0 });
        let _ = write_u32(&mut out, triples.len() as u32);
        for &(i, j, k) in triples {
            let _ = write_u16(&mut out, i);
            let _ = write_u16(&mut out, j);
            let _ = write_u16(&mut out, k);
        }
        (TensorEncoding::SparseTriplesU16, out)
    }
}

/// Decode a single algebra's tensor payload slice fetched via HTTP Range or stage chunk cache.
pub fn decode_tensor_payload(encoding: TensorEncoding, mut slice: &[u8]) -> io::Result<DecodedTensor> {
    match encoding {
        TensorEncoding::ProceduralOnly => Ok(DecodedTensor::ProceduralOnly),
        TensorEncoding::DenseBitPackedU32 => {
            let dimension = read_u16(&mut slice)?;
            let is_superalgebra = read_u8(&mut slice)? != 0;
            let num_pairs = read_u32(&mut slice)? as usize;
            let mut pair_masks = Vec::with_capacity(num_pairs);
            for _ in 0..num_pairs {
                pair_masks.push(read_u32(&mut slice)?);
            }
            let mut square_masks = Vec::new();
            if is_superalgebra {
                for _ in 0..(dimension as usize) {
                    square_masks.push(read_u32(&mut slice)?);
                }
            }
            Ok(DecodedTensor::DenseBitPackedU32 {
                dimension,
                is_superalgebra,
                pair_masks,
                square_masks,
            })
        }
        TensorEncoding::SparseTriplesU16 => {
            let dimension = read_u16(&mut slice)?;
            let is_superalgebra = read_u8(&mut slice)? != 0;
            let count = read_u32(&mut slice)? as usize;
            let mut triples = Vec::with_capacity(count);
            for _ in 0..count {
                let i = read_u16(&mut slice)?;
                let j = read_u16(&mut slice)?;
                let k = read_u16(&mut slice)?;
                triples.push((i, j, k));
            }
            Ok(DecodedTensor::SparseTriplesU16 {
                dimension,
                is_superalgebra,
                triples,
            })
        }
    }
}
