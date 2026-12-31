//! Pure-`std` `--probe-json` stdin/stdout fast invariant probe for `citf_playground.py`.
//! Zero external crates; strict 7-bit ASCII JSON output.

#![allow(dead_code)]

use std::collections::BTreeMap;
use std::io::{self, Read};

#[derive(Debug, Clone)]
enum JVal {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Arr(Vec<JVal>),
    Obj(BTreeMap<String, JVal>),
}

fn skip_ws(b: &[u8], pos: &mut usize) {
    while *pos < b.len() && matches!(b[*pos], b' ' | b'\t' | b'\r' | b'\n') {
        *pos += 1;
    }
}

fn parse_str(b: &[u8], pos: &mut usize) -> Result<String, String> {
    if *pos >= b.len() || b[*pos] != b'"' {
        return Err("Expected '\"'".to_string());
    }
    *pos += 1;
    let mut out = String::new();
    while *pos < b.len() {
        let c = b[*pos];
        *pos += 1;
        if c == b'"' {
            return Ok(out);
        }
        if c == b'\\' {
            if *pos >= b.len() {
                return Err("Unterminated string escape".to_string());
            }
            let esc = b[*pos];
            *pos += 1;
            match esc {
                b'"' => out.push('"'),
                b'\\' => out.push('\\'),
                b'/' => out.push('/'),
                b'b' => out.push('\u{0008}'),
                b'f' => out.push('\u{000c}'),
                b'n' => out.push('\n'),
                b'r' => out.push('\r'),
                b't' => out.push('\t'),
                b'u' => {
                    if *pos + 4 > b.len() {
                        return Err("Short \\u escape".to_string());
                    }
                    let hex = std::str::from_utf8(&b[*pos..*pos + 4]).map_err(|e| e.to_string())?;
                    let cp = u32::from_str_radix(hex, 16).map_err(|e| e.to_string())?;
                    *pos += 4;
                    if let Some(ch) = char::from_u32(cp) {
                        out.push(ch);
                    }
                }
                other => out.push(other as char),
            }
        } else {
            out.push(c as char);
        }
    }
    Err("Unterminated JSON string".to_string())
}

fn parse_val(b: &[u8], pos: &mut usize) -> Result<JVal, String> {
    skip_ws(b, pos);
    if *pos >= b.len() {
        return Err("Unexpected EOF in JSON".to_string());
    }
    match b[*pos] {
        b'"' => Ok(JVal::Str(parse_str(b, pos)?)),
        b'{' => {
            *pos += 1;
            let mut map = BTreeMap::new();
            skip_ws(b, pos);
            if *pos < b.len() && b[*pos] == b'}' {
                *pos += 1;
                return Ok(JVal::Obj(map));
            }
            loop {
                skip_ws(b, pos);
                let k = parse_str(b, pos)?;
                skip_ws(b, pos);
                if *pos >= b.len() || b[*pos] != b':' {
                    return Err("Expected ':'".to_string());
                }
                *pos += 1;
                let v = parse_val(b, pos)?;
                map.insert(k, v);
                skip_ws(b, pos);
                if *pos < b.len() && b[*pos] == b',' {
                    *pos += 1;
                } else if *pos < b.len() && b[*pos] == b'}' {
                    *pos += 1;
                    break;
                } else {
                    return Err("Expected ',' or '}'".to_string());
                }
            }
            Ok(JVal::Obj(map))
        }
        b'[' => {
            *pos += 1;
            let mut arr = Vec::new();
            skip_ws(b, pos);
            if *pos < b.len() && b[*pos] == b']' {
                *pos += 1;
                return Ok(JVal::Arr(arr));
            }
            loop {
                let v = parse_val(b, pos)?;
                arr.push(v);
                skip_ws(b, pos);
                if *pos < b.len() && b[*pos] == b',' {
                    *pos += 1;
                } else if *pos < b.len() && b[*pos] == b']' {
                    *pos += 1;
                    break;
                } else {
                    return Err("Expected ',' or ']'".to_string());
                }
            }
            Ok(JVal::Arr(arr))
        }
        b't' if b[*pos..].starts_with(b"true") => {
            *pos += 4;
            Ok(JVal::Bool(true))
        }
        b'f' if b[*pos..].starts_with(b"false") => {
            *pos += 5;
            Ok(JVal::Bool(false))
        }
        b'n' if b[*pos..].starts_with(b"null") => {
            *pos += 4;
            Ok(JVal::Null)
        }
        c if c == b'-' || c.is_ascii_digit() => {
            let start = *pos;
            if b[*pos] == b'-' {
                *pos += 1;
            }
            while *pos < b.len() && b[*pos].is_ascii_digit() {
                *pos += 1;
            }
            let int_slice = std::str::from_utf8(&b[start..*pos]).map_err(|e| e.to_string())?;
            let val = int_slice.parse::<i64>().map_err(|e| e.to_string())?;
            while *pos < b.len() && matches!(b[*pos], b'.' | b'e' | b'E' | b'+' | b'-' | b'0'..=b'9') {
                *pos += 1;
            }
            Ok(JVal::Int(val))
        }
        other => Err(format!("Unexpected byte '{}' at {}", other as char, *pos)),
    }
}

// [CHAR2_KERNEL_WIRED_V1] Delegate F_2 bit-slice primitives to char2_kernel::bitmat
use char2_kernel::bitmat::{
    first_set_bit_words as first_set_bit,
    gf2_rank_words,
    is_zero_words as is_zero,
    xor_words_into as xor_into,
};

struct AdSlab {
    data: Vec<u64>,
    d: usize,
    words: usize,
}

impl AdSlab {
    fn new(d: usize, words: usize) -> Self {
        Self {
            data: vec![0u64; d * d * words],
            d,
            words,
        }
    }

    #[inline]
    fn cell(&self, i: usize, j: usize) -> &[u64] {
        let start = (i * self.d + j) * self.words;
        &self.data[start..start + self.words]
    }

    #[inline]
    fn set_cell(&mut self, i: usize, j: usize, src: &[u64]) {
        let start = (i * self.d + j) * self.words;
        self.data[start..start + self.words].copy_from_slice(src);
    }

    fn apply_ad(&self, i: usize, vec_mask: &[u64]) -> Vec<u64> {
        let mut out = vec![0u64; self.words];
        for (wi, &w0) in vec_mask.iter().enumerate() {
            let mut w = w0;
            while w != 0 {
                let b = w.trailing_zeros() as usize;
                let idx = wi * 64 + b;
                if idx < self.d {
                    xor_into(&mut out, self.cell(i, idx));
                }
                w &= w - 1;
            }
        }
        out
    }
}

pub fn run_probe_json_stdin() -> Result<(), String> {
    let mut buf = String::new();
    io::stdin().read_to_string(&mut buf).map_err(|e| e.to_string())?;
    let rendered = probe_json_str(&buf)?;
    println!("{}", rendered);
    Ok(())
}

pub fn probe_json_str(buf: &str) -> Result<String, String> {
    let mut pos = 0usize;
    let root = parse_val(buf.as_bytes(), &mut pos)?;
    let obj = match &root {
        JVal::Obj(m) => m,
        _ => return Err("Root JSON must be an object".to_string()),
    };

    let d = match obj.get("dim").or_else(|| obj.get("d")) {
        Some(JVal::Int(v)) if *v >= 0 && (*v as usize) <= 2048 => *v as usize,
        _ => return Err("Missing or invalid dim (0..=2048)".to_string()),
    };
    if d == 0 {
        return Ok("{\"dim\":0,\"nnz_pairs\":0,\"alternating_mod2\":true,\"jacobi_mod2\":true,\"jacobi_failures\":0,\"derived_dim\":0,\"center_dim\":0,\"rank\":0,\"max_kirillov_rank_f2\":0,\"inner_2map_restrictable\":true}".to_string());
    }

    let words = (d + 63) / 64;
    let mut diag: Vec<Vec<u64>> = vec![vec![0u64; words]; d];
    let mut upper: BTreeMap<(usize, usize), Vec<u64>> = BTreeMap::new();
    let mut lower: BTreeMap<(usize, usize), Vec<u64>> = BTreeMap::new();

    if let Some(JVal::Arr(items)) = obj.get("brackets").or_else(|| obj.get("upper_tri")) {
        for item in items {
            let JVal::Arr(triple) = item else { continue };
            if triple.len() != 3 {
                continue;
            }
            let (JVal::Int(i_raw), JVal::Int(j_raw)) = (&triple[0], &triple[1]) else { continue };
            if *i_raw < 0 || *j_raw < 0 {
                continue;
            }
            let (i, j) = (*i_raw as usize, *j_raw as usize);
            if i >= d || j >= d {
                continue;
            }

            let mut mask = vec![0u64; words];
            match &triple[2] {
                JVal::Obj(rhs_map) => {
                    for (k_str, v_val) in rhs_map {
                        if let (Ok(k), JVal::Int(c)) = (k_str.parse::<usize>(), v_val) {
                            if k < d && (c.rem_euclid(2) == 1) {
                                mask[k / 64] ^= 1u64 << (k % 64);
                            }
                        }
                    }
                }
                JVal::Int(k_raw) => {
                    if *k_raw >= 0 && (*k_raw as usize) < d {
                        let k = *k_raw as usize;
                        mask[k / 64] ^= 1u64 << (k % 64);
                    }
                }
                JVal::Arr(k_arr) => {
                    for kv in k_arr {
                        if let JVal::Int(k_raw) = kv {
                            if *k_raw >= 0 && (*k_raw as usize) < d {
                                let k = *k_raw as usize;
                                mask[k / 64] ^= 1u64 << (k % 64);
                            }
                        }
                    }
                }
                _ => {}
            }

            if is_zero(&mask) {
                continue;
            }
            if i == j {
                xor_into(&mut diag[i], &mask);
            } else if i < j {
                let ent = upper.entry((i, j)).or_insert_with(|| vec![0u64; words]);
                xor_into(ent, &mask);
            } else {
                let ent = lower.entry((j, i)).or_insert_with(|| vec![0u64; words]);
                xor_into(ent, &mask);
            }
        }
    }

    let mut alternating_ok = diag.iter().all(|v| is_zero(v));
    for (key, lvec) in lower {
        if let Some(uvec) = upper.get(&key) {
            if uvec != &lvec {
                alternating_ok = false;
            }
        } else {
            upper.insert(key, lvec);
        }
    }

    let mut ad_slab = AdSlab::new(d, words);
    let mut derived_rows: Vec<Vec<u64>> = Vec::new();
    let mut nnz_pairs = 0usize;
    for (&(i, j), mask) in &upper {
        if !is_zero(mask) {
            nnz_pairs += 1;
            ad_slab.set_cell(i, j, mask);
            ad_slab.set_cell(j, i, mask);
            derived_rows.push(mask.clone());
        }
    }

    let derived_dim = gf2_rank_words(&derived_rows);

    let mut center_constraints: Vec<Vec<u64>> = Vec::new();
    for j in 0..d {
        for k in 0..d {
            let mut row = vec![0u64; words];
            for i in 0..d {
                if ((ad_slab.cell(i, j)[k / 64] >> (k % 64)) & 1) == 1 {
                    row[i / 64] |= 1u64 << (i % 64);
                }
            }
            if !is_zero(&row) {
                center_constraints.push(row);
            }
        }
    }
    let center_dim = d.saturating_sub(gf2_rank_words(&center_constraints));

    let mut jacobi_failures = 0usize;
    if d <= 256 {
        for i in 0..d {
            for j in (i + 1)..d {
                for k in (j + 1)..d {
                    let mut t1 = ad_slab.apply_ad(i, ad_slab.cell(j, k));
                    let t2 = ad_slab.apply_ad(j, ad_slab.cell(k, i));
                    let t3 = ad_slab.apply_ad(k, ad_slab.cell(i, j));
                    xor_into(&mut t1, &t2);
                    xor_into(&mut t1, &t3);
                    if !is_zero(&t1) {
                        jacobi_failures += 1;
                    }
                }
            }
        }
    }
    let jacobi_ok = alternating_ok && (jacobi_failures == 0);

    let mut chis: Vec<Vec<u64>> = Vec::new();
    if d <= 8 {
        for m in 1..(1usize << d) {
            chis.push(vec![m as u64]);
        }
    } else {
        for k in 0..d {
            let mut c = vec![0u64; words];
            c[k / 64] = 1u64 << (k % 64);
            chis.push(c);
        }
        let mut st = 0x2026_1218_CA7A_1065u64 ^ (d as u64);
        for _ in 0..64 {
            let mut c = vec![0u64; words];
            for w in 0..words {
                st ^= st << 13;
                st ^= st >> 7;
                st ^= st << 17;
                c[w] = st;
            }
            if d % 64 != 0 {
                c[words - 1] &= (1u64 << (d % 64)) - 1;
            }
            if !is_zero(&c) {
                chis.push(c);
            }
        }
    }
    let mut max_kirillov = 0usize;
    for chi in &chis {
        let mut b_rows = vec![vec![0u64; words]; d];
        for (&(i, j), mask) in &upper {
            let mut parity = 0u32;
            for (mw, cw) in mask.iter().zip(chi.iter()) {
                parity ^= (mw & cw).count_ones();
            }
            if (parity & 1) == 1 {
                b_rows[i][j / 64] |= 1u64 << (j % 64);
                b_rows[j][i / 64] |= 1u64 << (i % 64);
            }
        }
        let rk = gf2_rank_words(&b_rows);
        if rk > max_kirillov {
            max_kirillov = rk;
        }
    }

    let restrictable_json = if d <= 96 {
        let mat_words = (d * d + 63) / 64;
        let mut ad_pivots: BTreeMap<usize, Vec<u64>> = BTreeMap::new();
        for k in 0..d {
            let mut cur = vec![0u64; mat_words];
            for j in 0..d {
                let col_j = ad_slab.cell(k, j);
                for r in 0..d {
                    if ((col_j[r / 64] >> (r % 64)) & 1) == 1 {
                        let bit = j * d + r;
                        cur[bit / 64] |= 1u64 << (bit % 64);
                    }
                }
            }
            while let Some(bit) = first_set_bit(&cur) {
                if let Some(piv) = ad_pivots.get(&bit) {
                    xor_into(&mut cur, piv);
                } else {
                    ad_pivots.insert(bit, cur);
                    break;
                }
            }
        }
        let mut all_in = true;
        for k in 0..d {
            let mut cur = vec![0u64; mat_words];
            for j in 0..d {
                let col_j = ad_slab.apply_ad(k, ad_slab.cell(k, j));
                for r in 0..d {
                    if ((col_j[r / 64] >> (r % 64)) & 1) == 1 {
                        let bit = j * d + r;
                        cur[bit / 64] |= 1u64 << (bit % 64);
                    }
                }
            }
            while let Some(bit) = first_set_bit(&cur) {
                if let Some(piv) = ad_pivots.get(&bit) {
                    xor_into(&mut cur, piv);
                } else {
                    all_in = false;
                    break;
                }
            }
            if !all_in {
                break;
            }
        }
        if all_in { "true" } else { "false" }
    } else {
        "null"
    };

    Ok(format!(
        "{{\"dim\":{},\"nnz_pairs\":{},\"alternating_mod2\":{},\"jacobi_mod2\":{},\"jacobi_failures\":{},\"derived_dim\":{},\"center_dim\":{},\"rank\":{},\"max_kirillov_rank_f2\":{},\"inner_2map_restrictable\":{}}}",
        d,
        nnz_pairs,
        if alternating_ok { "true" } else { "false" },
        if jacobi_ok { "true" } else { "false" },
        jacobi_failures,
        derived_dim,
        center_dim,
        derived_dim,
        max_kirillov,
        restrictable_json
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verify_probe_json_slab_kernel() {
        let so3 = probe_json_str("{\"dim\":3,\"brackets\":[[0,1,2],[1,2,0],[0,2,1]]}").unwrap();
        assert!(so3.contains("\"jacobi_mod2\":true"));
        assert!(so3.contains("\"derived_dim\":3"));
        assert!(so3.contains("\"center_dim\":0"));

        let h65 = probe_json_str("{\"dim\":65,\"brackets\":[[0,64,1]]}").unwrap();
        assert!(h65.contains("\"dim\":65"));
        assert!(h65.contains("\"jacobi_mod2\":true"));
        assert!(h65.contains("\"derived_dim\":1"));
        assert!(so3.contains("\"inner_2map_restrictable\":false"));
        assert!(h65.contains("\"center_dim\":63"));
        assert!(h65.contains("\"inner_2map_restrictable\":true"));
    }
}
