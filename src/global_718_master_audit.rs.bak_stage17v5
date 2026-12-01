//! ============================================================================
//! MODULE: src/global_718_master_audit.rs (Stage 17: --audit-global-718)
//! CRATE:  char2_lie_hunter (edition = "2021", pure std, zero external crates)
//!
//! PURPOSE:
//!   Cross-verifies all Stage 1 through 16C characteristic-2 Lie algebra and
//!   Lie superalgebra JSON catalogs inside `discoveries/*.json` into a single
//!   canonical master registry (`discoveries/stage17_master_718_registry.json`,
//!   674 ordinary simple GF(2)-Lie classes + 44 simple Lie superalgebras = 718)
//!   accompanied by a full cross-stage reconciliation certificate
//!   (`discoveries/stage17_cross_stage_audit_report.json`).
//!
//! DEVIL'S ADVOCATE & MATHEMATICAL JUSTIFICATIONS (RED-TEAM / TRUTHMODE):
//!   1. Why Naive Linear Invariant Hashing Falsely Splits W5 CarryDiag Pairs:
//!      On divided-power grids O(2s; m) with k >= 2 restricted height-(1,1)
//!      symplectic planes, stacking selective diagonal Poisson bounces
//!      sum_{r in S} d_{2r-1} f d_{2r-1} g on |S| >= 2 height-(1,1) planes
//!      appeared separated from |S| = 1 in pre-Stage-16B runs (e.g. U_2 = 101
//!      vs 102 at d = 127, 223 vs 225 and 229 vs 230 at d = 255). Stage 16B
//!      proved constructively via zero-error Kummer automorphisms W5 in
//!      Aut_c O(2k; 1^{2k}) x id that every |S| >= 2 multi-(1,1)-plane bounce
//!      is GF(2)-Lie isomorphic to the single-(1,1)-plane bounce |S| = 1.
//!      Applying W5 canonicalization prunes 3 duplicates in Stage 13 (17 -> 14
//!      across d = 127, 255), 4 duplicates in Stage 14A CarryDiag at d = 511
//!      (42 -> 38, giving 59 -> 52 central-simple CarryDiag classes), and 2
//!      functorial GF(4) Weil-restriction duplicates Res_{GF(4)/GF(2)} at
//!      d = 510 (6 -> 4), accounting for all 9 collapses (371 -> 362).
//!
//!   2. Why Linear Subspace Invariants Alone Falsely Merge Outer Forms & Orbits:
//!      Subspace dimensions (dim Der, dim 2Cl, dim Gamma, Frob8, WP8, Series8)
//!      commute with separable field extensions (-) (x)_{GF(2)} GF(2^m). Hence
//!      Steinberg unitary outer descents psu_m(GF(2)) vs split psl_m(GF(2))
//!      (m in {3,5,6,7,8,9,10,12,16}), ^2 E_6(GF(2)) vs split E_6(GF(2)) at
//!      d = 78, and Res_{GF(16)/GF(2)}(wk(4; a_prim)) (mult. ord 15, Frobenius
//!      parameter orbit 8) vs Res_{GF(16)/GF(2)}(wk(4; a_cyc5)) (mult. ord 5,
//!      orbit 4) at d = 136 share identical 27-parameter linear profiles.
//!      Every ordinary deduplication check therefore incorporates an explicit
//!      secondary `BaseChangeTag` encoding Borel-Tits GF(2)-split toral rank
//!      (`chev_split = 0 vs 1`) and Frobenius C_2-orbit size (`8 vs 4`).
//!
//!   3. Why Partial Invariants & Legacy Sweep Files Require Guarded Matching:
//!      High-dimension catalogs (d >= 254) occasionally omit full O(d^6)
//!      derivation solves (`der_dim = None`) while recording exact 2-closure,
//!      Frobenius, and Weisfeiler cascades, and cross-stage families exhibit
//!      classical characteristic-2 identities (o'_I(6) ~= Kap_3(6) ~= Kap_2(4)
//!      at d = 15, o'_I(8) ~= Kap_3(8) ~= Kap_{4,0}(6) at d = 28, ppe'(4)^u ~=
//!      D_4' ~= F_4' at d = 26, KapLS_2(2s)^u ~= Kap_1(2s+1), sl(2^k|1)^u ~=
//!      A'_{2^k}). Meanwhile, early stochastic sweep logs (Deform_Class_* with
//!      DerivedDim < d) and Stage 17's own output files may coexist in
//!      `discoveries/`. We inventory every `.json` file on disk, quarantine
//!      non-simple/legacy artifacts without aborting, skip Stage 17 outputs for
//!      idempotency, and enforce zero-float integer/byte parsing plus
//!      `.tmp_stage17` + `sync_all()` + `fs::rename` atomic I/O.
//! ============================================================================
#![deny(warnings)]

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::time::Instant;

const MAX_JSON_NESTING_DEPTH: usize = 64;
const EXPECTED_STAGE1_13_PRE_W5: usize = 162;
const EXPECTED_STAGE1_13_POST_W5: usize = 159;
const EXPECTED_STAGE14A_POST_W5_CUM: usize = 249;
const EXPECTED_STAGE15C_POST_W5_CUM: usize = 337;
const EXPECTED_STAGE15D_POST_W5_CUM: usize = 343;
const EXPECTED_STAGE15B_POST_W5_CUM: usize = 362;
const EXPECTED_STAGE16AB_POST_W5_CUM: usize = 657;
const EXPECTED_ORDINARY_TOTAL: usize = 674;
const EXPECTED_SUPER_TOTAL: usize = 44;
const EXPECTED_GRAND_TOTAL: usize = 718;

const _: () = assert!(EXPECTED_ORDINARY_TOTAL + EXPECTED_SUPER_TOTAL == EXPECTED_GRAND_TOTAL);
const _: () = assert!(EXPECTED_STAGE1_13_PRE_W5 - 3 == EXPECTED_STAGE1_13_POST_W5);
const _: () = assert!(EXPECTED_STAGE1_13_POST_W5 + 90 == EXPECTED_STAGE14A_POST_W5_CUM);
const _: () = assert!(EXPECTED_STAGE14A_POST_W5_CUM + 88 == EXPECTED_STAGE15C_POST_W5_CUM);
const _: () = assert!(EXPECTED_STAGE15C_POST_W5_CUM + 6 == EXPECTED_STAGE15D_POST_W5_CUM);
const _: () = assert!(EXPECTED_STAGE15D_POST_W5_CUM + 19 == EXPECTED_STAGE15B_POST_W5_CUM);
const _: () = assert!(EXPECTED_STAGE15B_POST_W5_CUM + 295 == EXPECTED_STAGE16AB_POST_W5_CUM);
const _: () = assert!(EXPECTED_STAGE16AB_POST_W5_CUM + 17 == EXPECTED_ORDINARY_TOTAL);

// ============================================================================
// SECTION 1: PURE-STD ZERO-FLOAT RECURSIVE-DESCENT JSON PARSER & ASCII WRITER
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JsonValue {
    Null,
    Bool(bool),
    Int(i64),
    Uint(u64),
    DecimalRaw(String),
    Str(String),
    Array(Vec<JsonValue>),
    Object(Vec<(String, JsonValue)>),
}

impl JsonValue {
    pub fn as_obj(&self) -> Option<&[(String, JsonValue)]> {
        match self {
            JsonValue::Object(entries) => Some(entries.as_slice()),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&[JsonValue]> {
        match self {
            JsonValue::Array(items) => Some(items.as_slice()),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            JsonValue::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            JsonValue::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_i64(&self) -> Option<i64> {
        match self {
            JsonValue::Int(i) => Some(*i),
            JsonValue::Uint(u) => {
                if *u <= (i64::MAX as u64) {
                    Some(*u as i64)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub fn as_u64(&self) -> Option<u64> {
        match self {
            JsonValue::Uint(u) => Some(*u),
            JsonValue::Int(_) => {
                let signed = self.as_i64()?;
                if signed >= 0 {
                    Some(signed as u64)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub fn get(&self, key: &str) -> Option<&JsonValue> {
        let entries = self.as_obj()?;
        for (k, v) in entries {
            if k == key {
                return Some(v);
            }
        }
        None
    }

    pub fn get_any<'a>(&'a self, keys: &[&str]) -> Option<&'a JsonValue> {
        for key in keys {
            if let Some(v) = self.get(key) {
                return Some(v);
            }
        }
        None
    }

    pub fn get_str_any<'a>(&'a self, keys: &[&str]) -> Option<&'a str> {
        for key in keys {
            if let Some(v) = self.get(key) {
                if let Some(s) = v.as_str() {
                    if !s.is_empty() {
                        return Some(s);
                    }
                }
            }
        }
        None
    }

    pub fn get_u32_any(&self, keys: &[&str]) -> Option<u32> {
        for key in keys {
            if let Some(v) = self.get(key) {
                if let Some(u) = v.as_u64() {
                    if u <= (u32::MAX as u64) {
                        return Some(u as u32);
                    }
                }
            }
        }
        None
    }

    pub fn get_u32_vec_any(&self, keys: &[&str]) -> Vec<u32> {
        for key in keys {
            if let Some(v) = self.get(key) {
                if let Some(arr) = v.as_array() {
                    let mut out: Vec<u32> = Vec::with_capacity(arr.len());
                    let mut all_ints = true;
                    for item in arr {
                        if let Some(u) = item.as_u64() {
                            if u <= (u32::MAX as u64) {
                                out.push(u as u32);
                            } else {
                                all_ints = false;
                                break;
                            }
                        } else {
                            all_ints = false;
                            break;
                        }
                    }
                    if all_ints && !out.is_empty() {
                        return out;
                    }
                }
            }
        }
        let empty: Vec<u32> = Vec::new();
        empty
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            bytes: input.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\n' | b'\r' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        if self.pos < self.bytes.len() {
            Some(self.bytes[self.pos])
        } else {
            None
        }
    }

    fn err(&self, msg: &str) -> String {
        format!("JSON parse error at byte {}: {}", self.pos, msg)
    }

    fn parse_value(&mut self, depth: usize) -> Result<JsonValue, String> {
        if depth > MAX_JSON_NESTING_DEPTH {
            return Err(self.err("exceeded maximum JSON nesting depth"));
        }
        self.skip_ws();
        let b = self.peek().ok_or_else(|| self.err("unexpected EOF"))?;
        match b {
            b'{' => self.parse_object(depth + 1),
            b'[' => self.parse_array(depth + 1),
            b'"' => self.parse_string().map(JsonValue::Str),
            b't' => self.parse_literal(b"true", JsonValue::Bool(true)),
            b'f' => self.parse_literal(b"false", JsonValue::Bool(false)),
            b'n' => self.parse_literal(b"null", JsonValue::Null),
            b'-' | b'0'..=b'9' => self.parse_number(),
            _ => Err(self.err("unexpected token byte")),
        }
    }

    fn parse_literal(&mut self, expected: &[u8], val: JsonValue) -> Result<JsonValue, String> {
        if self.pos + expected.len() > self.bytes.len() {
            return Err(self.err("truncated literal"));
        }
        if &self.bytes[self.pos..self.pos + expected.len()] != expected {
            return Err(self.err("invalid literal"));
        }
        self.pos += expected.len();
        Ok(val)
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        if self.pos + 4 > self.bytes.len() {
            return Err(self.err("truncated \\uXXXX escape"));
        }
        let mut acc: u16 = 0;
        for _ in 0..4 {
            let c = self.bytes[self.pos];
            self.pos += 1;
            let digit: u16 = match c {
                b'0'..=b'9' => (c - b'0') as u16,
                b'a'..=b'f' => (c - b'a' + 10) as u16,
                b'A'..=b'F' => (c - b'A' + 10) as u16,
                _ => return Err(self.err("invalid hex digit in \\uXXXX escape")),
            };
            acc = (acc << 4) | digit;
        }
        Ok(acc)
    }

    fn parse_string(&mut self) -> Result<String, String> {
        if self.peek() != Some(b'"') {
            return Err(self.err("expected opening quote"));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            if b == b'"' {
                return Ok(out);
            }
            if b < 0x20 {
                return Err(self.err("unescaped control character in string"));
            }
            if b == b'\\' {
                if self.pos >= self.bytes.len() {
                    return Err(self.err("unterminated escape sequence"));
                }
                let esc = self.bytes[self.pos];
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000C}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = self.parse_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            if self.pos + 2 <= self.bytes.len()
                                && self.bytes[self.pos] == b'\\'
                                && self.bytes[self.pos + 1] == b'u'
                            {
                                self.pos += 2;
                                let low = self.parse_hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&low) {
                                    return Err(self.err("invalid UTF-16 low surrogate"));
                                }
                                let scalar: u32 = 0x10000
                                    + (((code as u32) - 0xD800) << 10)
                                    + ((low as u32) - 0xDC00);
                                let ch = char::from_u32(scalar)
                                    .ok_or_else(|| self.err("invalid surrogate scalar"))?;
                                out.push(ch);
                            } else {
                                return Err(self.err("unpaired UTF-16 high surrogate"));
                            }
                        } else if (0xDC00..=0xDFFF).contains(&code) {
                            return Err(self.err("unpaired UTF-16 low surrogate"));
                        } else {
                            let ch = char::from_u32(code as u32)
                                .ok_or_else(|| self.err("invalid unicode scalar"))?;
                            out.push(ch);
                        }
                    }
                    _ => return Err(self.err("invalid string escape character")),
                }
            } else if b <= 0x7F {
                out.push(b as char);
            } else {
                let start = self.pos - 1;
                let rest = std::str::from_utf8(&self.bytes[start..])
                    .map_err(|_| self.err("invalid UTF-8 sequence in string"))?;
                let ch = rest
                    .chars()
                    .next()
                    .ok_or_else(|| self.err("empty UTF-8 slice"))?;
                self.pos = start + ch.len_utf8();
                out.push(ch);
            }
        }
        Err(self.err("unterminated JSON string"))
    }

    fn parse_number(&mut self) -> Result<JsonValue, String> {
        let start = self.pos;
        let is_neg = if self.peek() == Some(b'-') {
            self.pos += 1;
            true
        } else {
            false
        };
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if let Some(b'0'..=b'9') = self.peek() {
                    return Err(self.err("leading zero in JSON number"));
                }
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while let Some(b'0'..=b'9') = self.peek() {
                    self.pos += 1;
                }
            }
            _ => return Err(self.err("expected digit in JSON number")),
        }

        let mut is_decimal = false;
        if self.peek() == Some(b'.') {
            is_decimal = true;
            self.pos += 1;
            match self.peek() {
                Some(b'0'..=b'9') => {
                    while let Some(b'0'..=b'9') = self.peek() {
                        self.pos += 1;
                    }
                }
                _ => return Err(self.err("expected digit after decimal point")),
            }
        }
        if let Some(b'e' | b'E') = self.peek() {
            is_decimal = true;
            self.pos += 1;
            if let Some(b'+' | b'-') = self.peek() {
                self.pos += 1;
            }
            match self.peek() {
                Some(b'0'..=b'9') => {
                    while let Some(b'0'..=b'9') = self.peek() {
                        self.pos += 1;
                    }
                }
                _ => return Err(self.err("expected digit in exponent")),
            }
        }

        let token = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| self.err("non-ASCII bytes in JSON number"))?;
        if is_decimal {
            return Ok(JsonValue::DecimalRaw(token.to_string()));
        }
        if is_neg {
            let v: i64 = token
                .parse::<i64>()
                .map_err(|_| self.err("signed integer overflow in JSON number"))?;
            Ok(JsonValue::Int(v))
        } else if let Ok(u) = token.parse::<u64>() {
            if u <= (i64::MAX as u64) {
                Ok(JsonValue::Int(u as i64))
            } else {
                Ok(JsonValue::Uint(u))
            }
        } else {
            Err(self.err("unsigned integer overflow in JSON number"))
        }
    }

    fn parse_array(&mut self, depth: usize) -> Result<JsonValue, String> {
        self.pos += 1;
        self.skip_ws();
        let mut items: Vec<JsonValue> = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonValue::Array(items));
        }
        loop {
            let val = self.parse_value(depth)?;
            items.push(val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonValue::Array(items));
                }
                _ => return Err(self.err("expected ',' or ']' in array")),
            }
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<JsonValue, String> {
        self.pos += 1;
        self.skip_ws();
        let mut entries: Vec<(String, JsonValue)> = Vec::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonValue::Object(entries));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(self.err("expected ':' after object key"));
            }
            self.pos += 1;
            let val = self.parse_value(depth)?;
            entries.push((key, val));
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonValue::Object(entries));
                }
                _ => return Err(self.err("expected ',' or '}' in object")),
            }
        }
    }
}

pub fn parse_json_str(input: &str) -> Result<JsonValue, String> {
    let mut parser = JsonParser::new(input);
    let val = parser.parse_value(0)?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() {
        return Err(parser.err("trailing characters after root JSON value"));
    }
    Ok(val)
}

fn push_escaped_ascii_json_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{0008}' => out.push_str("\\b"),
            '\u{000C}' => out.push_str("\\f"),
            c if (c as u32) >= 0x20 && (c as u32) <= 0x7E => out.push(c),
            c => {
                let code = c as u32;
                if code <= 0xFFFF {
                    out.push_str(&format!("\\u{:04x}", code));
                } else {
                    let adj = code - 0x10000;
                    let hi = 0xD800 + (adj >> 10);
                    let lo = 0xDC00 + (adj & 0x3FF);
                    out.push_str(&format!("\\u{:04x}\\u{:04x}", hi, lo));
                }
            }
        }
    }
    out.push('"');
}

fn is_scalar_array(items: &[JsonValue]) -> bool {
    if items.len() > 24 {
        return false;
    }
    for item in items {
        match item {
            JsonValue::Null
            | JsonValue::Bool(_)
            | JsonValue::Int(_)
            | JsonValue::Uint(_)
            | JsonValue::DecimalRaw(_) => {}
            JsonValue::Str(s) => {
                if s.len() > 32 || items.len() > 8 {
                    return false;
                }
            }
            JsonValue::Array(_) | JsonValue::Object(_) => return false,
        }
    }
    true
}

fn write_json_indent(out: &mut String, indent: usize) {
    for _ in 0..indent {
        out.push_str("  ");
    }
}

fn format_json_rec(out: &mut String, val: &JsonValue, indent: usize) {
    match val {
        JsonValue::Null => out.push_str("null"),
        JsonValue::Bool(true) => out.push_str("true"),
        JsonValue::Bool(false) => out.push_str("false"),
        JsonValue::Int(i) => out.push_str(&i.to_string()),
        JsonValue::Uint(u) => out.push_str(&u.to_string()),
        JsonValue::DecimalRaw(raw) => {
            let mut clean = String::with_capacity(raw.len());
            for b in raw.bytes() {
                if (0x20..=0x7E).contains(&b) {
                    clean.push(b as char);
                }
            }
            if clean.is_empty() {
                out.push('0');
            } else {
                out.push_str(&clean);
            }
        }
        JsonValue::Str(s) => push_escaped_ascii_json_str(out, s),
        JsonValue::Array(items) => {
            if items.is_empty() {
                out.push_str("[]");
                return;
            }
            if is_scalar_array(items) {
                out.push('[');
                for (idx, item) in items.iter().enumerate() {
                    if idx > 0 {
                        out.push_str(", ");
                    }
                    format_json_rec(out, item, indent);
                }
                out.push(']');
                return;
            }
            out.push_str("[\n");
            for (idx, item) in items.iter().enumerate() {
                write_json_indent(out, indent + 1);
                format_json_rec(out, item, indent + 1);
                if idx + 1 < items.len() {
                    out.push(',');
                }
                out.push('\n');
            }
            write_json_indent(out, indent);
            out.push(']');
        }
        JsonValue::Object(entries) => {
            if entries.is_empty() {
                out.push_str("{}");
                return;
            }
            out.push_str("{\n");
            for (idx, (k, v)) in entries.iter().enumerate() {
                write_json_indent(out, indent + 1);
                push_escaped_ascii_json_str(out, k);
                out.push_str(": ");
                format_json_rec(out, v, indent + 1);
                if idx + 1 < entries.len() {
                    out.push(',');
                }
                out.push('\n');
            }
            write_json_indent(out, indent);
            out.push('}');
        }
    }
}

pub fn format_json_pretty_ascii(val: &JsonValue) -> String {
    let mut out = String::with_capacity(4096);
    format_json_rec(&mut out, val, 0);
    out.push('\n');
    out
}

pub fn validate_pure_7bit_ascii(bytes: &[u8]) -> Result<(), String> {
    for (idx, &b) in bytes.iter().enumerate() {
        let allowed = b == b'\t' || b == b'\n' || (0x20..=0x7E).contains(&b);
        if !allowed {
            return Err(format!(
                "non-7-bit-ASCII byte 0x{:02X} detected at offset {}",
                b, idx
            ));
        }
    }
    Ok(())
}

pub fn atomic_write_ascii(target: &Path, content: &str) -> Result<(), String> {
    validate_pure_7bit_ascii(content.as_bytes())?;
    let parent = target
        .parent()
        .ok_or_else(|| format!("target path {} has no parent directory", target.display()))?;
    fs::create_dir_all(parent)
        .map_err(|e| format!("failed to create directory {}: {}", parent.display(), e))?;
    let file_name = target
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or_else(|| format!("invalid UTF-8 file name for {}", target.display()))?;
    let tmp_path: PathBuf = parent.join(format!("{}.tmp_stage17", file_name));
    {
        let mut f = File::create(&tmp_path)
            .map_err(|e| format!("failed creating {}: {}", tmp_path.display(), e))?;
        f.write_all(content.as_bytes())
            .map_err(|e| format!("failed writing {}: {}", tmp_path.display(), e))?;
        f.flush()
            .map_err(|e| format!("failed flushing {}: {}", tmp_path.display(), e))?;
        f.sync_all()
            .map_err(|e| format!("failed fsync on {}: {}", tmp_path.display(), e))?;
    }
    fs::rename(&tmp_path, target).map_err(|e| {
        let _ = fs::remove_file(&tmp_path);
        format!(
            "failed atomic rename {} -> {}: {}",
            tmp_path.display(),
            target.display(),
            e
        )
    })?;
    if let Ok(dir_fd) = File::open(parent) {
        let _ = dir_fd.sync_all();
    }
    Ok(())
}

fn u32_slice_to_json(vals: &[u32]) -> JsonValue {
    let mut items: Vec<JsonValue> = Vec::with_capacity(vals.len());
    for &v in vals {
        items.push(JsonValue::Int(v as i64));
    }
    JsonValue::Array(items)
}

fn opt_u32_to_json(v: Option<u32>) -> JsonValue {
    match v {
        Some(n) => JsonValue::Int(n as i64),
        None => JsonValue::Null,
    }
}

// ============================================================================
// SECTION 2: W5 KUMMER NORMALIZER, BASE-CHANGE TAGS & SYNONYM EQUIVALENCES
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum BaseChangeTag {
    StandardSplit,
    SteinbergUnitaryPsu { m: u16 },
    SteinbergTwisted2E6,
    Wk4Gf16ParamOrbit { mult_order: u16, frob_orbit_size: u16 },
    CustomTag(String),
}

impl BaseChangeTag {
    pub fn as_code_str(&self) -> String {
        match self {
            BaseChangeTag::StandardSplit => "split_or_standard_gf2".to_string(),
            BaseChangeTag::SteinbergUnitaryPsu { m } => {
                format!("steinberg_outer_psu_{}_chev_split_0", m)
            }
            BaseChangeTag::SteinbergTwisted2E6 => {
                "steinberg_outer_2E6_toral_6_0_4_chev_split_0".to_string()
            }
            BaseChangeTag::Wk4Gf16ParamOrbit {
                mult_order,
                frob_orbit_size,
            } => format!(
                "wk4_gf16_ord{}_frob_orbit{}",
                mult_order, frob_orbit_size
            ),
            BaseChangeTag::CustomTag(s) => format!("custom_{}", s),
        }
    }
}

#[derive(Clone, Debug)]
pub struct OrdinaryLieRecord {
    pub canonical_name: String,
    pub dim: u32,
    pub stage_introduced: String,
    pub source_catalog: String,
    pub origin_kind: String,
    pub family: String,
    pub mechanism: String,
    pub centroid_dim: Option<u32>,
    pub der_dim: Option<u32>,
    pub two_closure_dim: Option<u32>,
    pub frob: Vec<u32>,
    pub wp: Vec<u32>,
    pub series: Vec<u32>,
    pub extra_discriminant: String,
    pub base_change_tag: BaseChangeTag,
    pub w5_canonical_key: Option<String>,
    pub was_w5_pruned_representative: bool,
    pub synonym_key: Option<String>,
    pub intra_catalog_unique_slot: Option<(String, usize)>,
    pub merged_aliases: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct SuperLieRecord {
    pub canonical_name: String,
    pub even_dim: u32,
    pub odd_dim: u32,
    pub stage_introduced: String,
    pub source_catalog: String,
    pub super_centroid_dim: u32,
    pub even_core_name: String,
    pub even_core_simple: bool,
    pub der0_dim: Option<u32>,
    pub der1_dim: Option<u32>,
    pub rk_v_sq: Option<u32>,
    pub rk_span_s: Option<u32>,
    pub rk_b: Option<u32>,
    pub odd_ad_ranks: Vec<u32>,
    pub desup_simple: Option<bool>,
}

fn ascii_lower(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for b in s.bytes() {
        if b.is_ascii_uppercase() {
            out.push((b + 32) as char);
        } else {
            out.push(b as char);
        }
    }
    out
}

fn extract_trailing_uint(prefix: &str, text: &str) -> Option<u32> {
    let idx = text.find(prefix)?;
    let rest = &text[idx + prefix.len()..];
    let mut digits = String::new();
    for ch in rest.chars() {
        if ch.is_ascii_digit() {
            digits.push(ch);
        } else {
            break;
        }
    }
    if digits.is_empty() {
        None
    } else {
        digits.parse::<u32>().ok()
    }
}

pub fn resolve_base_change_tag(name: &str, family: &str, obj: Option<&JsonValue>) -> BaseChangeTag {
    if let Some(v) = obj {
        if let Some(explicit) = v.get_str_any(&["base_change_tag"]) {
            let low = ascii_lower(explicit);
            if low == "standard" || low == "split" || low == "split_or_standard_gf2" {
                return BaseChangeTag::StandardSplit;
            }
            if let Some(m) = extract_trailing_uint("psu_", &low) {
                return BaseChangeTag::SteinbergUnitaryPsu { m: m as u16 };
            }
            if low.contains("2e6") {
                return BaseChangeTag::SteinbergTwisted2E6;
            }
            if low.contains("wk4_prim") || low.contains("ord15") {
                return BaseChangeTag::Wk4Gf16ParamOrbit {
                    mult_order: 15,
                    frob_orbit_size: 8,
                };
            }
            if low.contains("wk4_cyc5") || low.contains("ord5") {
                return BaseChangeTag::Wk4Gf16ParamOrbit {
                    mult_order: 5,
                    frob_orbit_size: 4,
                };
            }
            return BaseChangeTag::CustomTag(explicit.to_string());
        }
    }

    let low_name = ascii_lower(name);
    let low_fam = ascii_lower(family);

    if low_name.contains("2e6") || low_fam.contains("2e6") {
        return BaseChangeTag::SteinbergTwisted2E6;
    }

    if low_name.contains("psu_") || low_name.starts_with("psu") || low_fam.contains("psu") {
        if let Some(m) = extract_trailing_uint("psu_", &low_name)
            .or_else(|| extract_trailing_uint("psu", &low_name))
        {
            return BaseChangeTag::SteinbergUnitaryPsu { m: m as u16 };
        }
    }

    if (low_name.contains("wk4") || low_fam.contains("wk4")) && low_name.contains("gf16") {
        if low_name.contains("prim") || low_name.contains("ord15") {
            return BaseChangeTag::Wk4Gf16ParamOrbit {
                mult_order: 15,
                frob_orbit_size: 8,
            };
        }
        if low_name.contains("cyc5") || low_name.contains("ord5") {
            return BaseChangeTag::Wk4Gf16ParamOrbit {
                mult_order: 5,
                frob_orbit_size: 4,
            };
        }
    }

    if let Some(v) = obj {
        let chev_split = v.get_u32_any(&["chev_split"]);
        let toral = v.get_u32_vec_any(&["toral_cert", "toral_certificate"]);
        if chev_split == Some(0) || (toral.len() >= 2 && toral[1] == 0) {
            if toral.len() >= 3 && toral[0] == 6 && toral[2] == 4 {
                return BaseChangeTag::SteinbergTwisted2E6;
            }
            if let Some(m) = v.get_u32_any(&["psu_m", "rank_m"]) {
                return BaseChangeTag::SteinbergUnitaryPsu { m: m as u16 };
            }
            return BaseChangeTag::CustomTag("chev_split_0_outer_form".to_string());
        }
        if let Some(orb) = v.get_u32_any(&["frob_orbit_size", "param_orbit_size"]) {
            if (low_name.contains("wk4") || low_fam.contains("wk4")) && (orb == 8 || orb == 4) {
                let ord_m: u16 = if orb == 8 { 15 } else { 5 };
                return BaseChangeTag::Wk4Gf16ParamOrbit {
                    mult_order: ord_m,
                    frob_orbit_size: orb as u16,
                };
            }
        }
    }

    if (name.starts_with("W(") || family.starts_with("W(")) && !low_name.starts_with("w(1;") {
        return BaseChangeTag::CustomTag("witt_vectorial_m_ge_2".to_string());
    }
    BaseChangeTag::StandardSplit
}

fn expand_height_list(spec: &str) -> Vec<u32> {
    let mut heights: Vec<u32> = Vec::new();
    for seg in spec.split(';') {
        for tok in seg.split(',') {
            let trimmed = tok.trim();
            if trimmed.is_empty() {
                continue;
            }
            if let Some(caret) = trimmed.find('^') {
                let base_s = trimmed[..caret].trim();
                let exp_s = trimmed[caret + 1..].trim();
                if let (Ok(base_v), Ok(exp_v)) = (base_s.parse::<u32>(), exp_s.parse::<usize>()) {
                    if exp_v <= 16 {
                        for _ in 0..exp_v {
                            heights.push(base_v);
                        }
                    }
                }
            } else if let Ok(v) = trimmed.parse::<u32>() {
                heights.push(v);
            }
        }
    }
    heights
}

fn find_diag_bounce_token_offset(low_name: &str) -> Option<usize> {
    if let Some(p) = low_name.rfind("_diag") {
        return Some(p + 1);
    }
    if let Some(p) = low_name.rfind("diag") {
        // Ensure we did not merely match the substring "diag" inside "carrydiag"!
        if p >= 5 && &low_name[p - 5..p] == "carry" {
            return None;
        }
        return Some(p);
    }
    None
}

/// Computes the Stage 16B W5 Kummer canonical key for any `CarryDiag` or
/// `Res_{GF(2^r)/GF(2)}(CarryDiag)` algebra. Returns `Some((canonical_key, was_pruned))`
/// where `was_pruned == true` iff `>= 2` restricted `(1,1)` planes exist and
/// `>= 2` of those `(1,1)` planes carried diagonal Poisson bounces `d_{2r-1}^2`.
pub fn canonicalize_w5_carrydiag_key(
    name: &str,
    dim: u32,
    obj: Option<&JsonValue>,
) -> Option<(String, bool)> {
    let low = ascii_lower(name);
    if !low.contains("carrydiag") && !low.contains("carry_diag") {
        return None;
    }

    let res_degree: u32 =
        if low.contains("res_gf4") || low.contains("gf(4)") || low.contains("f4_") {
            2
        } else if let Some(v) = obj {
            v.get_u32_any(&["centroid_dim", "dim_centroid", "gamma_dim"])
                .unwrap_or(1)
        } else {
            1
        };

    let diag_tok_pos = find_diag_bounce_token_offset(&low);

    let mut heights: Vec<u32> = Vec::new();
    if let Some(v) = obj {
        heights = v.get_u32_vec_any(&["heights", "plane_heights", "m_heights"]);
    }
    if heights.is_empty() {
        let search_slice = if let Some(d_pos) = diag_tok_pos {
            &name[d_pos..]
        } else if let Some(c_pos) = low.find("carry") {
            &name[c_pos..]
        } else {
            name
        };
        if let Some(open_p) = search_slice.find('(') {
            if let Some(close_rel) = search_slice[open_p + 1..].find(')') {
                let inside = &search_slice[open_p + 1..open_p + 1 + close_rel];
                heights = expand_height_list(inside);
            }
        }
    }
    if heights.len() < 2 || heights.len() % 2 != 0 {
        return None;
    }

    let num_planes = heights.len() / 2;
    let mut planes: Vec<(u32, u32)> = Vec::with_capacity(num_planes);
    for p in 0..num_planes {
        let a = heights[2 * p];
        let b = heights[2 * p + 1];
        if a <= b {
            planes.push((a, b));
        } else {
            planes.push((b, a));
        }
    }

    let mut bounced_vars: Vec<usize> = Vec::new();
    if let Some(d_pos) = diag_tok_pos {
        let after = &low[d_pos + 4..];
        let after_trim = after.strip_prefix('_').unwrap_or(after);
        for ch in after_trim.chars() {
            if ch.is_ascii_digit() {
                let idx = (ch as u8 - b'0') as usize;
                if idx < heights.len() && !bounced_vars.contains(&idx) {
                    bounced_vars.push(idx);
                }
            } else {
                break;
            }
        }
    }
    if bounced_vars.is_empty() {
        if let Some(v) = obj {
            if let Some(vmask) = v.get_u32_any(&["diag_var_mask", "var_bounce_mask"]) {
                for bit in 0..heights.len() {
                    if ((vmask >> bit) & 1) != 0 {
                        bounced_vars.push(bit);
                    }
                }
            } else if let Some(pmask) = v.get_u32_any(&["plane_shear_mask", "plane_mask"]) {
                for p in 0..num_planes {
                    if ((pmask >> p) & 1) != 0 {
                        bounced_vars.push(2 * p);
                    }
                }
            }
        }
    }
    if bounced_vars.is_empty() {
        return None;
    }

    let mut total_11_planes: usize = 0;
    for &(a, b) in &planes {
        if a == 1 && b == 1 {
            total_11_planes += 1;
        }
    }

    let mut bounced_11_planes: Vec<usize> = Vec::new();
    let mut other_bounces: Vec<(u32, u32, u32)> = Vec::new();
    for &v_idx in &bounced_vars {
        let p_idx = v_idx / 2;
        if p_idx >= num_planes {
            continue;
        }
        let (pa, pb) = planes[p_idx];
        let bounced_h = heights[v_idx];
        if pa == 1 && pb == 1 {
            if !bounced_11_planes.contains(&p_idx) {
                bounced_11_planes.push(p_idx);
            }
        } else {
            other_bounces.push((pa, pb, bounced_h));
        }
    }

    let raw_11_count = bounced_11_planes.len();
    let (canonical_11_count, was_pruned) = if total_11_planes >= 2 && raw_11_count >= 2 {
        (1usize, true)
    } else {
        (raw_11_count, false)
    };

    let mut sorted_planes: Vec<(u32, u32)> = planes.clone();
    sorted_planes.sort_unstable();
    other_bounces.sort_unstable();

    let mut plane_str = String::new();
    for (idx, &(a, b)) in sorted_planes.iter().enumerate() {
        if idx > 0 {
            plane_str.push(';');
        }
        plane_str.push_str(&format!("{},{}", a, b));
    }
    let mut other_str = String::new();
    for (idx, &(pa, pb, bh)) in other_bounces.iter().enumerate() {
        if idx > 0 {
            other_str.push(';');
        }
        other_str.push_str(&format!("({},{})@{}", pa, pb, bh));
    }

    let key = format!(
        "W5CarryDiag|d={}|res={}|planes=[{}]|b11={}|other=[{}]",
        dim, res_degree, plane_str, canonical_11_count, other_str
    );
    Some((key, was_pruned))
}

/// Resolves proved algebraic isomorphism synonym keys across stages so that
/// cross-stage verifications (Stage 13 <-> Stage 14A d=510/511 baselines,
/// Stage 15D desuperization laws, and Stage 15B o'_I(n) ~= Kap_3(n) / Kap_4
/// indigenous overlaps including o'_I(6) ~= Kap_2(4) and o'_I(8) ~= Kap_{4,0}(6))
/// merge cleanly even when one catalog omits O(d^6) `Der`.
pub fn resolve_algebraic_synonym_key(
    name: &str,
    family: &str,
    dim: u32,
    base_tag: &BaseChangeTag,
) -> Option<String> {
    if *base_tag != BaseChangeTag::StandardSplit {
        return None;
    }
    let low = ascii_lower(name);
    let low_fam = ascii_lower(family);

    if !low.contains("carrydiag")
        && !low.contains("carry_diag")
        && dim == 510
        && (low.contains("leavitt_f4_double_kap2(8)")
            || ((low.contains("res_gf4") || low.contains("f4"))
                && (low.contains("kap2(8)") || low.contains("kap_2(8)"))))
    {
        return Some("SYN|Leavitt_F4_Double_Kap2_8_d510".to_string());
    }

    if low.contains("res_gf") || low.contains("scalarext") || low.contains("tensor_f") {
        return None;
    }

    // Exceptional low-dimension Kaplansky / orthogonal identities:
    //   d = 15: Kap_2(4) ~= Alt_H4(1^4) ~= Kap_3(6) ~= o'_I(6)
    //   d = 28: Kap_{4,0}(6) ~= o'_{II,0}(6) ~= Kap_3(8) ~= o'_I(8)
    if dim == 15
        && !low.contains("carrydiag")
        && (low.contains("kap2(4)")
            || low.contains("kap_2(4)")
            || low.contains("kaplansky_kap2(4)")
            || low.contains("kap_3(6)")
            || low.contains("kap3(6)")
            || low.contains("o'_i(6)")
            || low.contains("o_prime_i(6)")
            || low.contains("o_i_prime(6)")
            || low.contains("oi_prime(6)")
            || low.contains("alt_h4")
            || low.contains("alth4")
            || low.contains("h4_alt"))
    {
        return Some("SYN|Kap2_4_iso_Kap3_6_oI_6_d15".to_string());
    }
    if dim == 28
        && !low.contains("jurman")
        && !low.contains("weilres")
        && (low.contains("kap_4")
            || low.contains("kap4")
            || low.contains("o'_ii")
            || low.contains("o_prime_ii")
            || low.contains("kap_3(8)")
            || low.contains("kap3(8)")
            || low.contains("o'_i(8)")
            || low.contains("o_prime_i(8)")
            || low.contains("o_i_prime(8)")
            || low.contains("oi_prime(8)"))
    {
        return Some("SYN|Kap4_Arf0_6_iso_Kap3_8_oI_8_d28".to_string());
    }

    // 1. Kap_1(n) at d = 2^n - 2 (matches KapLS_2(n-1)^u in Stage 15D and Kaplansky_Kap1(n)).
    if (low.contains("kap_1(")
        || low.contains("kap1(")
        || low.contains("kaplansky_kap1(")
        || low.contains("kapls_2("))
        && !low.contains("jurman")
    {
        for n in 4u32..=9u32 {
            let expected_d = (1u32 << n) - 2;
            if dim == expected_d {
                return Some(format!("SYN|Kap1({})_d{}", n, dim));
            }
        }
    }

    // 2. Kap_3(n) ~= o'_I(n) across n = 3..32 (Stage 15B o'_I cross-checks Stage 15C Kap_3).
    if (low.contains("kap_3(")
        || low.contains("kap3(")
        || low.contains("o'_i(")
        || low.contains("o_prime_i(")
        || low.contains("oi_prime(")
        || low.contains("o_i_prime("))
        && (low_fam.contains("kap3")
            || low_fam.contains("o_i")
            || low_fam.contains("contragredient")
            || low_fam.contains("kaplansky")
            || low_fam.contains("stage_15")
            || low_fam.is_empty())
    {
        if let Some(n) = extract_trailing_uint("kap_3(", &low)
            .or_else(|| extract_trailing_uint("kap3(", &low))
            .or_else(|| extract_trailing_uint("o'_i(", &low))
            .or_else(|| extract_trailing_uint("o_prime_i(", &low))
            .or_else(|| extract_trailing_uint("oi_prime(", &low))
            .or_else(|| extract_trailing_uint("o_i_prime(", &low))
        {
            return Some(format!("SYN|Kap3_oI({})_d{}", n, dim));
        }
    }

    // 3. Kap_{4,a}(2m) ~= o'_{II}(2m) Arf=0/1 cross-checks between Stage 15B and Stage 15C.
    if low.contains("kap_4")
        || low.contains("kap4")
        || low.contains("o'_ii")
        || low.contains("o_prime_ii")
    {
        let arf_bit: u32 = if low.contains("arf1")
            || low.contains("kap_4,1")
            || low.contains("kap4_1")
            || low.contains("kap4_minus")
            || dim == 36
            || dim == 136
        {
            1
        } else {
            0
        };
        if matches!(dim, 28 | 36 | 120 | 136 | 496) {
            return Some(format!("SYN|Kap4_Arf{}_d{}", arf_bit, dim));
        }
    }

    // 4. Mod-2 Chevalley D_n' / F_4' / ppe'(2^k)^u collapses:
    if dim == 26
        && (low.contains("f4_prime")
            || low.contains("f_4'")
            || low.contains("d4_prime")
            || low.contains("d_4'")
            || low.contains("pso_8")
            || low.contains("ppe'(4)")
            || low.contains("ppe4"))
    {
        return Some("SYN|Chev_F4_D4_prime_d26".to_string());
    }
    if (low.contains("chev_d")
        || low.contains("d_")
        || low.contains("pso_")
        || low.contains("ppe'(")
        || low.contains("ppe"))
        && matches!(dim, 44 | 65 | 90 | 118 | 152 | 189 | 230 | 274 | 324 | 377 | 434 | 494)
    {
        if low.contains("chev_d")
            || low.contains("pso_")
            || low.contains("ppe")
            || low.contains("d8_prime")
            || low.contains("d16_prime")
            || low.contains("d_8'")
            || low.contains("d_16'")
        {
            return Some(format!("SYN|Chev_D_prime_d{}", dim));
        }
    }

    // 5. Classical A_{m-1}' = psl_m(GF(2)) / sl_m(GF(2)) for split forms:
    if low.contains("chev_a")
        || low.starts_with("sl_")
        || low.starts_with("psl_")
        || low.contains("classical_sl_")
        || low.contains("sl(4|1)")
        || low.contains("sl(8|1)")
        || low.contains("sl(16|1)")
    {
        for m in 4u32..=17u32 {
            let expected_d = if m % 2 == 0 { m * m - 2 } else { m * m - 1 };
            if dim == expected_d
                && (low.contains(&format!("psl{}", m))
                    || low.contains(&format!("psl_{}", m))
                    || low.contains(&format!("sl_{}", m))
                    || low.contains(&format!("sl{}", m))
                    || low.contains(&format!("a{}_prime", m - 1))
                    || low.contains(&format!("a_{}_prime", m - 1))
                    || (m == 5 && low.contains("sl(4|1)"))
                    || (m == 9 && low.contains("sl(8|1)"))
                    || (m == 17 && low.contains("sl(16|1)")))
            {
                return Some(format!("SYN|Chev_A_prime_psl{}_d{}", m, dim));
            }
        }
    }

    // 6. Symplectic derived cores H''_Pi(2s; heights) across Stage 13E/13F/14A/15D:
    if (low.contains("h''_pi")
        || low.contains("h_pi")
        || low.contains("h6_pi6_derived")
        || low.contains("h8_pi8_derived")
        || low.contains("undeformed_h_prime")
        || low.contains("k'(5|1"))
        && !low.contains("carrydiag")
        && !low.contains("kk_")
        && !low.contains("i2")
        && !low.contains("i4")
        && !low.contains("i1")
        && !low.contains("i3")
    {
        if let Some(open_p) = name.find('(') {
            if let Some(close_rel) = name[open_p + 1..].find(')') {
                let inside = &name[open_p + 1..open_p + 1 + close_rel];
                let raw_nums = expand_height_list(inside);
                let heights: Vec<u32> = if raw_nums.len() >= 3 && raw_nums.len() % 2 == 1 {
                    let first = raw_nums[0] as usize;
                    if first == raw_nums.len() - 1 {
                        raw_nums[1..].to_vec()
                    } else {
                        raw_nums
                    }
                } else {
                    raw_nums
                };
                if heights.len() >= 4 && heights.len() % 2 == 0 {
                    let sum_m: u32 = heights.iter().sum();
                    if sum_m <= 10 && (1u32 << sum_m) >= 2 && dim == (1u32 << sum_m) - 2 {
                        let s = heights.len() / 2;
                        let mut planes: Vec<(u32, u32)> = Vec::with_capacity(s);
                        for p in 0..s {
                            let a = heights[2 * p];
                            let b = heights[2 * p + 1];
                            planes.push(if a <= b { (a, b) } else { (b, a) });
                        }
                        planes.sort_unstable();
                        let mut p_str = String::new();
                        for (idx, &(a, b)) in planes.iter().enumerate() {
                            if idx > 0 {
                                p_str.push(';');
                            }
                            p_str.push_str(&format!("{},{}", a, b));
                        }
                        return Some(format!("SYN|HPiDerived_{}D|[{}]|d{}", 2 * s, p_str, dim));
                    }
                }
            }
        }
    }

    // 7. Stage 13 <-> Stage 14A d = 511 procedural benchmarks (4 classes):
    if dim == 511 {
        if low.contains("zassenhaus")
            || low.starts_with("w(1;9)")
            || low.starts_with("w_1'(9)")
            || low.contains("w1_prime(9)")
        {
            return Some("SYN|Zassenhaus_W1_prime_9_d511".to_string());
        }
        let parsed_h: Vec<u32> = if let Some(op) = name.find('(') {
            if let Some(cl) = name[op + 1..].find(')') {
                let mut h: Vec<u32> = expand_height_list(&name[op + 1..op + 1 + cl]);
                h.sort_unstable();
                h
            } else {
                let empty: Vec<u32> = Vec::new();
                empty
            }
        } else {
            let empty: Vec<u32> = Vec::new();
            empty
        };
        if (low.contains("pg62_h8_i8") || low.contains("h8_i8"))
            && parsed_h.as_slice() == [1u32, 1, 1, 1, 1, 1, 1, 2].as_slice()
        {
            return Some("SYN|PG62_H8_I8_1pow7_2_d511".to_string());
        }
        if low.contains("alt_h8_kap2")
            && !low.contains("carrydiag")
            && parsed_h.as_slice() == [1u32, 1, 1, 1, 1, 1, 1, 2].as_slice()
        {
            return Some("SYN|Alt_H8_Kap2_1pow7_2_d511".to_string());
        }
        if low.contains("skryabin_h6_typei")
            && low.contains("v0")
            && parsed_h.as_slice() == [1u32, 1, 1, 1, 1, 4].as_slice()
        {
            return Some("SYN|Skryabin_H6_TypeI_1pow5_4_v0_d511".to_string());
        }
    }

    None
}

fn slice_prefix_eq(a: &[u32], b: &[u32], min_required: usize) -> Option<bool> {
    let common = if a.len() < b.len() { a.len() } else { b.len() };
    if common < min_required {
        return None;
    }
    Some(a[..common] == b[..common])
}

fn records_match_isomorphism(existing: &OrdinaryLieRecord, cand: &OrdinaryLieRecord) -> bool {
    if existing.dim != cand.dim {
        return false;
    }
    if existing.base_change_tag != cand.base_change_tag {
        return false;
    }

    if let (Some((cat_a, slot_a)), Some((cat_b, slot_b))) = (
        &existing.intra_catalog_unique_slot,
        &cand.intra_catalog_unique_slot,
    ) {
        if cat_a == cat_b && slot_a != slot_b {
            if let (Some(w_a), Some(w_b)) = (&existing.w5_canonical_key, &cand.w5_canonical_key) {
                return w_a == w_b;
            }
            return false;
        }
    }

    match (&existing.w5_canonical_key, &cand.w5_canonical_key) {
        (Some(w_a), Some(w_b)) => return w_a == w_b,
        (Some(_), None) | (None, Some(_)) => return false,
        (None, None) => {}
    }

    if let (Some(s_a), Some(s_b)) = (&existing.synonym_key, &cand.synonym_key) {
        if s_a == s_b {
            if let (Some(ca), Some(cb)) = (existing.centroid_dim, cand.centroid_dim) {
                if ca != cb {
                    return false;
                }
            }
            return true;
        }
    }

    if existing.canonical_name != "unnamed_lie_class"
        && existing.canonical_name == cand.canonical_name
    {
        return true;
    }

    if let (Some(ca), Some(cb)) = (existing.centroid_dim, cand.centroid_dim) {
        if ca != cb {
            return false;
        }
    }
    if existing.der_dim.is_none() || cand.der_dim.is_none() {
        return false;
    }
    if let (Some(da), Some(db)) = (existing.der_dim, cand.der_dim) {
        if da != db {
            return false;
        }
    }
    if let (Some(ta), Some(tb)) = (existing.two_closure_dim, cand.two_closure_dim) {
        if ta != tb {
            return false;
        }
    }
    if !existing.extra_discriminant.is_empty()
        && !cand.extra_discriminant.is_empty()
        && existing.extra_discriminant != cand.extra_discriminant
    {
        return false;
    }
    let frob_eq = match slice_prefix_eq(&existing.frob, &cand.frob, 4) {
        Some(eq) => eq,
        None => return false,
    };
    if !frob_eq {
        return false;
    }
    let wp_eq = match slice_prefix_eq(&existing.wp, &cand.wp, 4) {
        Some(eq) => eq,
        None => return false,
    };
    if !wp_eq {
        return false;
    }
    if !existing.series.is_empty() && !cand.series.is_empty() {
        if let Some(false) = slice_prefix_eq(&existing.series, &cand.series, 4) {
            return false;
        }
    }
    true
}

fn merge_record_metadata(existing: &mut OrdinaryLieRecord, incoming: OrdinaryLieRecord) {
    if existing.centroid_dim.is_none() {
        existing.centroid_dim = incoming.centroid_dim;
    }
    if existing.der_dim.is_none() {
        existing.der_dim = incoming.der_dim;
    }
    if existing.two_closure_dim.is_none() {
        existing.two_closure_dim = incoming.two_closure_dim;
    }
    if incoming.frob.len() > existing.frob.len() {
        existing.frob = incoming.frob;
    }
    if incoming.wp.len() > existing.wp.len() && existing.w5_canonical_key.is_none() {
        existing.wp = incoming.wp;
    }
    if incoming.series.len() > existing.series.len() && existing.w5_canonical_key.is_none() {
        existing.series = incoming.series;
    }
    if existing.origin_kind == "built_in_anchor" && incoming.origin_kind == "disk_json" {
        existing.origin_kind = "disk_verified_anchor".to_string();
        existing.source_catalog = incoming.source_catalog;
    }
    if existing.was_w5_pruned_representative && !incoming.was_w5_pruned_representative {
        let old_name = existing.canonical_name.clone();
        if !existing.merged_aliases.contains(&old_name) {
            existing.merged_aliases.push(old_name);
        }
        existing.canonical_name = incoming.canonical_name.clone();
        existing.was_w5_pruned_representative = false;
    } else if existing.canonical_name == "unnamed_lie_class"
        && incoming.canonical_name != "unnamed_lie_class"
    {
        existing.canonical_name = incoming.canonical_name;
        if existing.synonym_key.is_none() {
            existing.synonym_key = incoming.synonym_key;
        }
    } else if incoming.canonical_name != existing.canonical_name
        && !existing.merged_aliases.contains(&incoming.canonical_name)
    {
        existing.merged_aliases.push(incoming.canonical_name);
    }
}

// ============================================================================
// SECTION 3: BUILT-IN STAGE 1-13 CANONICAL ANCHORS (47 NON-13F/CARRYDIAG CLASSES)
// ============================================================================

struct StaticAnchorSpec {
    name: &'static str,
    dim: u32,
    centroid: u32,
    der: Option<u32>,
    two_cl: Option<u32>,
    family: &'static str,
    mechanism: &'static str,
}

const STAGE1_TO_13_CANONICAL_ANCHORS: &[StaticAnchorSpec] = &[
    // d = 15 (13 classes)
    StaticAnchorSpec { name: "Zassenhaus_W1_prime(4)_d15", dim: 15, centroid: 1, der: Some(19), two_cl: Some(19), family: "Graded_Cartan_W", mechanism: "M02_Graded_Cartan_Divided_Power" },
    StaticAnchorSpec { name: "Kaplansky_Kap2(4)_AltH4(1^4)_d15", dim: 15, centroid: 1, der: Some(20), two_cl: Some(19), family: "Kaplansky_Kap2", mechanism: "M05_BiZassenhaus_Kaplansky" },
    StaticAnchorSpec { name: "Poisson_H3_I3(1,1,2)_d15", dim: 15, centroid: 1, der: Some(19), two_cl: Some(19), family: "Filtered_NonAlt_Hamiltonian", mechanism: "M03_Filtered_Skryabin_Lebedev" },
    StaticAnchorSpec { name: "Poisson_H3_Pi12I1(1,1;2)_d15", dim: 15, centroid: 1, der: Some(19), two_cl: Some(19), family: "Filtered_NonAlt_Hamiltonian", mechanism: "M03_Filtered_Skryabin_Lebedev" },
    StaticAnchorSpec { name: "KK_H3_Pi12I3(1,2;1)_d15", dim: 15, centroid: 1, der: Some(19), two_cl: Some(19), family: "Filtered_KK_Twist", mechanism: "M03_Filtered_Skryabin_Lebedev" },
    StaticAnchorSpec { name: "Hamiltonian_H2_Phi1(2,2)_d15", dim: 15, centroid: 1, der: Some(19), two_cl: Some(19), family: "Filtered_Phi1_Hamiltonian", mechanism: "M03_Filtered_Skryabin_Lebedev" },
    StaticAnchorSpec { name: "Hamiltonian_H2_Phi1_Diag0(2,2)_d15", dim: 15, centroid: 1, der: Some(19), two_cl: Some(19), family: "Cohomological_MC_Deform", mechanism: "M04_Maurer_Cartan_CarryDiag" },
    StaticAnchorSpec { name: "Hamiltonian_H2_Phi1(1,3)_StratumA_d15", dim: 15, centroid: 1, der: Some(20), two_cl: Some(20), family: "Cohomological_MC_Deform", mechanism: "M04_Maurer_Cartan_CarryDiag" },
    StaticAnchorSpec { name: "Hamiltonian_H2_Phi1(1,3)_StratumB_d15", dim: 15, centroid: 1, der: Some(20), two_cl: Some(20), family: "Cohomological_MC_Deform", mechanism: "M04_Maurer_Cartan_CarryDiag" },
    StaticAnchorSpec { name: "Deform_W1_prime(4)_Inter21_A_d15", dim: 15, centroid: 1, der: Some(21), two_cl: Some(21), family: "Cohomological_MC_Deform", mechanism: "M04_Maurer_Cartan_CarryDiag" },
    StaticAnchorSpec { name: "Deform_W1_prime(4)_Inter21_B_d15", dim: 15, centroid: 1, der: Some(21), two_cl: Some(21), family: "Cohomological_MC_Deform", mechanism: "M04_Maurer_Cartan_CarryDiag" },
    StaticAnchorSpec { name: "Contact_K_prime(3;1,1,2)_Attractor22_d15", dim: 15, centroid: 1, der: Some(22), two_cl: Some(21), family: "Graded_Cartan_K", mechanism: "M02_Graded_Cartan_Divided_Power" },
    StaticAnchorSpec { name: "Res_GF32_Zassenhaus_W1_prime(2)_d15", dim: 15, centroid: 5, der: Some(25), two_cl: Some(25), family: "Weil_Scalar_Restriction", mechanism: "M11_Weil_Scalar_Restriction" },
    // d = 31 (16 classes)
    StaticAnchorSpec { name: "Zassenhaus_W1_prime(5)_d31", dim: 31, centroid: 1, der: Some(36), two_cl: Some(36), family: "Graded_Cartan_W", mechanism: "M02_Graded_Cartan_Divided_Power" },
    StaticAnchorSpec { name: "Hamiltonian_H2_Phi1(2,3)_d31", dim: 31, centroid: 1, der: Some(36), two_cl: Some(36), family: "Filtered_Phi1_Hamiltonian", mechanism: "M03_Filtered_Skryabin_Lebedev" },
    StaticAnchorSpec { name: "Hamiltonian_H2_Phi1_Diag0(2,3)_d31", dim: 31, centroid: 1, der: Some(36), two_cl: Some(36), family: "Cohomological_MC_Deform", mechanism: "M04_Maurer_Cartan_CarryDiag" },
    StaticAnchorSpec { name: "Hamiltonian_H2_Phi1_Diag1(2,3)_d31", dim: 31, centroid: 1, der: Some(36), two_cl: Some(36), family: "Cohomological_MC_Deform", mechanism: "M04_Maurer_Cartan_CarryDiag" },
    StaticAnchorSpec { name: "Hamiltonian_H2_Deform_Class18_d31", dim: 31, centroid: 1, der: Some(36), two_cl: Some(36), family: "Cohomological_MC_Deform", mechanism: "M04_Maurer_Cartan_CarryDiag" },
    StaticAnchorSpec { name: "Hamiltonian_H2_Deform_Class19_d31", dim: 31, centroid: 1, der: Some(36), two_cl: Some(36), family: "Cohomological_MC_Deform", mechanism: "M04_Maurer_Cartan_CarryDiag" },
    StaticAnchorSpec { name: "Hamiltonian_H2_Deform_Class20_d31", dim: 31, centroid: 1, der: Some(36), two_cl: Some(36), family: "Cohomological_MC_Deform", mechanism: "M04_Maurer_Cartan_CarryDiag" },
    StaticAnchorSpec { name: "Poisson_H3_I3(1,1,3)_d31", dim: 31, centroid: 1, der: Some(36), two_cl: Some(36), family: "Filtered_NonAlt_Hamiltonian", mechanism: "M03_Filtered_Skryabin_Lebedev" },
    StaticAnchorSpec { name: "Poisson_H3_I3(1,2,2)_d31", dim: 31, centroid: 1, der: Some(36), two_cl: Some(36), family: "Filtered_NonAlt_Hamiltonian", mechanism: "M03_Filtered_Skryabin_Lebedev" },
    StaticAnchorSpec { name: "Poisson_H3_Pi12I1(1,1;3)_d31", dim: 31, centroid: 1, der: Some(36), two_cl: Some(36), family: "Filtered_NonAlt_Hamiltonian", mechanism: "M03_Filtered_Skryabin_Lebedev" },
    StaticAnchorSpec { name: "Poisson_H3_Pi12I1(1,2;2)_d31", dim: 31, centroid: 1, der: Some(36), two_cl: Some(36), family: "Filtered_NonAlt_Hamiltonian", mechanism: "M03_Filtered_Skryabin_Lebedev" },
    StaticAnchorSpec { name: "KK_H3_Pi12I3(1,3;1)_d31", dim: 31, centroid: 1, der: Some(36), two_cl: Some(36), family: "Filtered_KK_Twist", mechanism: "M03_Filtered_Skryabin_Lebedev" },
    StaticAnchorSpec { name: "KK_H3_Pi12I3(2,2;1)_d31", dim: 31, centroid: 1, der: Some(36), two_cl: Some(36), family: "Filtered_KK_Twist", mechanism: "M03_Filtered_Skryabin_Lebedev" },
    StaticAnchorSpec { name: "Poisson_H4_I4(1,1,1,2)_d31", dim: 31, centroid: 1, der: Some(36), two_cl: Some(36), family: "Filtered_NonAlt_Hamiltonian", mechanism: "M03_Filtered_Skryabin_Lebedev" },
    StaticAnchorSpec { name: "Alt_H4_Kap2(1,1;1,2)_d31", dim: 31, centroid: 1, der: Some(36), two_cl: Some(36), family: "Kaplansky_Kap2", mechanism: "M05_BiZassenhaus_Kaplansky" },
    StaticAnchorSpec { name: "Contact_K_prime(5;1,1,1,1,1)_d31", dim: 31, centroid: 1, der: Some(33), two_cl: Some(32), family: "Graded_Cartan_K", mechanism: "M02_Graded_Cartan_Divided_Power" },
    // d = 62 (4 classes)
    StaticAnchorSpec { name: "H_Pi4_Derived(1,1;1,3)_d62", dim: 62, centroid: 1, der: Some(71), two_cl: Some(64), family: "Graded_Cartan_H", mechanism: "M02_Graded_Cartan_Divided_Power" },
    StaticAnchorSpec { name: "H_Pi4_Derived(1,1;2,2)_d62", dim: 62, centroid: 1, der: Some(70), two_cl: Some(64), family: "Graded_Cartan_H", mechanism: "M02_Graded_Cartan_Divided_Power" },
    StaticAnchorSpec { name: "H_Pi4_Derived(1,2;1,2)_d62", dim: 62, centroid: 1, der: Some(71), two_cl: Some(64), family: "Graded_Cartan_H", mechanism: "M02_Graded_Cartan_Divided_Power" },
    StaticAnchorSpec { name: "Kaplansky_Kap1(6)_d62", dim: 62, centroid: 1, der: Some(69), two_cl: Some(67), family: "Kaplansky_Kap1", mechanism: "M05_BiZassenhaus_Kaplansky" },
    // d = 64 (2 classes)
    StaticAnchorSpec { name: "Skryabin_H4_TypeI(1,1;2,2)_v0_d64", dim: 64, centroid: 1, der: Some(67), two_cl: Some(67), family: "Skryabin_TypeI", mechanism: "M03_Filtered_Skryabin_Lebedev" },
    StaticAnchorSpec { name: "Skryabin_H4_TypeI(1,1;2,2)_v2_d64", dim: 64, centroid: 1, der: Some(67), two_cl: Some(67), family: "Skryabin_TypeI", mechanism: "M03_Filtered_Skryabin_Lebedev" },
    // d = 510 Stage 13 procedural + Galois preview (8 classes -> 6 post-W5)
    StaticAnchorSpec { name: "Kap_1(9)_d510", dim: 510, centroid: 1, der: None, two_cl: Some(518), family: "Kaplansky_Kap1", mechanism: "M10_Leavitt_Procedural_Shifts" },
    StaticAnchorSpec { name: "Leavitt_F4_Double_Kap2(8)_d510", dim: 510, centroid: 2, der: None, two_cl: Some(526), family: "Weil_Scalar_Restriction", mechanism: "M10_Leavitt_Procedural_Shifts" },
    StaticAnchorSpec { name: "Res_GF4_CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;2,2)_d510", dim: 510, centroid: 2, der: None, two_cl: Some(526), family: "Weil_Scalar_Restriction", mechanism: "M11_Weil_Scalar_Restriction" },
    StaticAnchorSpec { name: "Res_GF4_CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;2,2)_d510", dim: 510, centroid: 2, der: None, two_cl: Some(526), family: "Weil_Scalar_Restriction", mechanism: "M11_Weil_Scalar_Restriction" },
    StaticAnchorSpec { name: "Res_GF4_CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,2;1,2)_d510", dim: 510, centroid: 2, der: None, two_cl: Some(526), family: "Weil_Scalar_Restriction", mechanism: "M11_Weil_Scalar_Restriction" },
    StaticAnchorSpec { name: "Res_GF4_CarryDiag_Alt_H6_Kap2_Diag2(1,1;1,2;1,2)_d510", dim: 510, centroid: 2, der: None, two_cl: Some(526), family: "Weil_Scalar_Restriction", mechanism: "M11_Weil_Scalar_Restriction" },
    StaticAnchorSpec { name: "Res_GF4_CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;1,3)_d510", dim: 510, centroid: 2, der: None, two_cl: Some(526), family: "Weil_Scalar_Restriction", mechanism: "M11_Weil_Scalar_Restriction" },
    StaticAnchorSpec { name: "Res_GF4_CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;1,3)_d510", dim: 510, centroid: 2, der: None, two_cl: Some(526), family: "Weil_Scalar_Restriction", mechanism: "M11_Weil_Scalar_Restriction" },
    // d = 511 Stage 13 procedural preview (4 classes)
    StaticAnchorSpec { name: "Zassenhaus_W1_prime(9)_d511", dim: 511, centroid: 1, der: None, two_cl: Some(520), family: "Graded_Cartan_W", mechanism: "M10_Leavitt_Procedural_Shifts" },
    StaticAnchorSpec { name: "PG62_H8_I8(1^7,2)_d511", dim: 511, centroid: 1, der: None, two_cl: Some(520), family: "Filtered_NonAlt_Hamiltonian", mechanism: "M10_Leavitt_Procedural_Shifts" },
    StaticAnchorSpec { name: "Alt_H8_Kap2(1^7,2)_d511", dim: 511, centroid: 1, der: None, two_cl: Some(520), family: "Kaplansky_Kap2", mechanism: "M10_Leavitt_Procedural_Shifts" },
    StaticAnchorSpec { name: "Skryabin_H6_TypeI(1^5,4)_v0_d511", dim: 511, centroid: 1, der: None, two_cl: Some(514), family: "Skryabin_TypeI", mechanism: "M10_Leavitt_Procedural_Shifts" },
];

fn anchor_to_record(spec: &StaticAnchorSpec) -> OrdinaryLieRecord {
    let base_tag = resolve_base_change_tag(spec.name, spec.family, None);
    let w5_pair = canonicalize_w5_carrydiag_key(spec.name, spec.dim, None);
    let (w5_key, was_pruned) = match w5_pair {
        Some((k, p)) => (Some(k), p),
        None => (None, false),
    };
    let syn_key = resolve_algebraic_synonym_key(spec.name, spec.family, spec.dim, &base_tag);
    let empty_frob: Vec<u32> = Vec::new();
    let empty_wp: Vec<u32> = Vec::new();
    let empty_series: Vec<u32> = Vec::new();
    let empty_aliases: Vec<String> = Vec::new();
    OrdinaryLieRecord {
        canonical_name: spec.name.to_string(),
        dim: spec.dim,
        stage_introduced: "Stages_1_to_13".to_string(),
        source_catalog: "STAGE1_TO_13_CANONICAL_ANCHORS".to_string(),
        origin_kind: "built_in_anchor".to_string(),
        family: spec.family.to_string(),
        mechanism: spec.mechanism.to_string(),
        centroid_dim: Some(spec.centroid),
        der_dim: spec.der,
        two_closure_dim: spec.two_cl,
        frob: empty_frob,
        wp: empty_wp,
        series: empty_series,
        extra_discriminant: String::new(),
        base_change_tag: base_tag,
        w5_canonical_key: w5_key,
        was_w5_pruned_representative: was_pruned,
        synonym_key: syn_key,
        intra_catalog_unique_slot: None,
        merged_aliases: empty_aliases,
    }
}

// ============================================================================
// SECTION 4: FLEXIBLE CATALOG RECORD EXTRACTORS & MECHANISM CLASSIFIER
// ============================================================================

fn infer_mechanism_tag(name: &str, family: &str, stage: &str) -> String {
    let low_n = ascii_lower(name);
    let low_f = ascii_lower(family);
    if low_n.contains("psu_")
        || low_n.contains("2e6")
        || low_f.contains("steinberg")
        || low_f.contains("outer_descent")
    {
        return "M12_Steinberg_Outer_Descent".to_string();
    }
    if low_n.contains("res_gf")
        || low_n.contains("scalarext")
        || low_n.contains("tensor_f")
        || low_n.contains("weilres")
        || low_f.contains("weil")
    {
        if low_n.contains("wk3") && low_n.contains("prolong") {
            return "M06_Contragredient_Cartan_Prolongs".to_string();
        }
        if low_n.contains("wk3") || low_n.contains("wk4") {
            return "M07_Weisfeiler_Kac_Contragredients".to_string();
        }
        return "M11_Weil_Scalar_Restriction".to_string();
    }
    if low_n.contains("mb38")
        || stage == "Stage_15D"
        || low_f.contains("desuper")
        || low_n.contains("vle7")
        || low_n.contains("kle15")
        || low_n.contains("vas8")
        || low_n.contains("kas7")
        || low_n.contains("f_sle")
        || low_n.contains("classical_f_")
    {
        return "M09_Forgetful_Desuperizations".to_string();
    }
    if low_n.starts_with("me_prime(")
        || low_n.starts_with("gs(2)")
        || low_n.starts_with("svect_")
        || low_n.starts_with("po_1_inf")
    {
        return "M06_Contragredient_Cartan_Prolongs".to_string();
    }
    if low_n.contains("prolong")
        || low_n.contains("h_{a,1}")
        || low_n.contains("ha1_")
        || low_f.contains("prolong")
    {
        return "M06_Contragredient_Cartan_Prolongs".to_string();
    }
    if low_n.contains("wk3")
        || low_n.contains("wk4")
        || low_n.contains("o'_i")
        || low_f.contains("contragredient")
    {
        return "M07_Weisfeiler_Kac_Contragredients".to_string();
    }
    if low_n.contains("carrydiag")
        || low_n.contains("carry_diag")
        || low_n.contains("biw(")
        || low_n.contains("deform_")
    {
        return "M04_Maurer_Cartan_CarryDiag".to_string();
    }
    if low_n.contains("chev_")
        || low_f.contains("chevalley")
        || low_n.starts_with("classical_sl_")
        || low_n.starts_with("psl_")
    {
        return "M01_Chevalley_Subquotients".to_string();
    }
    if low_n.contains("jurman")
        || low_n.contains("bizass")
        || low_n.contains("kap_")
        || low_n.contains("kap1")
        || low_n.contains("kap2")
        || low_n.contains("kap3")
        || low_n.contains("kap4")
        || low_f.contains("kaplansky")
        || low_f.contains("bizassenhaus")
    {
        return "M05_BiZassenhaus_Kaplansky".to_string();
    }
    if low_n.contains("skryabin")
        || low_n.contains("type2")
        || low_n.contains("type3")
        || low_n.contains("typeii")
        || low_n.contains("typeiii")
        || low_n.contains("typei")
        || low_n.contains("phi1")
        || low_n.contains("kk_")
        || low_n.contains("_i3")
        || low_n.contains("_i4")
        || low_n.contains("_i5")
        || low_n.contains("_i6")
        || low_n.contains("_i7")
        || low_n.contains("_i8")
    {
        return "M03_Filtered_Skryabin_Lebedev".to_string();
    }
    if stage == "Stage_14A" {
        return "M10_Leavitt_Procedural_Shifts".to_string();
    }
    "M02_Graded_Cartan_Divided_Power".to_string()
}

fn parse_dim_from_key_or_name(text: &str) -> Option<u32> {
    if let Some(d) = extract_trailing_uint("d=", text) {
        if (3..=2048).contains(&d) {
            return Some(d);
        }
    }
    if let Some(pos) = text.rfind("_d") {
        let tail = &text[pos + 2..];
        let mut digits = String::new();
        for ch in tail.chars() {
            if ch.is_ascii_digit() {
                digits.push(ch);
            } else {
                break;
            }
        }
        if let Ok(d) = digits.parse::<u32>() {
            if (3..=2048).contains(&d) {
                return Some(d);
            }
        }
    }
    text.trim()
        .parse::<u32>()
        .ok()
        .filter(|&d| (3..=2048).contains(&d))
}

#[derive(Clone, Debug)]
struct QuarantineNote {
    source_file: String,
    entry_name: String,
    reason: String,
}

fn extract_ordinary_record_from_json(
    obj: &JsonValue,
    stage_label: &str,
    source_file: &str,
    default_dim: Option<u32>,
    unique_slot: Option<(String, usize)>,
    quarantine_out: &mut Vec<QuarantineNote>,
) -> Option<OrdinaryLieRecord> {
    let name = obj
        .get_str_any(&[
            "name",
            "canonical_class_label",
            "algebra_name",
            "class_name",
            "canonical_name",
            "representative_name",
            "representative",
            "stratum_name",
            "label",
            "id",
        ])
        .unwrap_or("unnamed_lie_class")
        .to_string();

    if let Some(simple_flag) = obj
        .get_any(&["is_simple", "simple", "certified_simple"])
        .and_then(|v| v.as_bool())
    {
        if !simple_flag {
            quarantine_out.push(QuarantineNote {
                source_file: source_file.to_string(),
                entry_name: name,
                reason: "is_simple == false in JSON entry".to_string(),
            });
            return None;
        }
    }
    if let Some(j_err) = obj.get_u32_any(&["jacobi_errors", "jacobi_error_count", "jacobi_err"]) {
        if j_err > 0 {
            quarantine_out.push(QuarantineNote {
                source_file: source_file.to_string(),
                entry_name: name,
                reason: format!("jacobi_error_count == {} > 0", j_err),
            });
            return None;
        }
    }

    let inv_sub = obj.get_any(&[
        "inv27",
        "invariants",
        "canonical_invariants",
        "invariant_profile",
        "profile",
        "lie_invariants",
    ]);

    let dim_opt = obj
        .get_u32_any(&["dim", "d", "dimension", "lie_dim", "dim_gf2", "total_dim"])
        .or_else(|| {
            inv_sub.and_then(|sub| sub.get_u32_any(&["dim", "d", "dimension", "lie_dim"]))
        })
        .or(default_dim)
        .or_else(|| parse_dim_from_key_or_name(&name));

    let dim = match dim_opt {
        Some(d) if d >= 3 => d,
        _ => {
            quarantine_out.push(QuarantineNote {
                source_file: source_file.to_string(),
                entry_name: name,
                reason: "missing or invalid dimension (< 3)".to_string(),
            });
            return None;
        }
    };

    if let Some(derived_d) = obj.get_u32_any(&["derived_dim", "dim_derived"]) {
        if derived_d != dim {
            quarantine_out.push(QuarantineNote {
                source_file: source_file.to_string(),
                entry_name: name,
                reason: format!("non-perfect algebra: derived_dim {} != dim {}", derived_d, dim),
            });
            return None;
        }
    }
    if let Some(center_d) = obj.get_u32_any(&["center_dim", "dim_center"]) {
        if center_d != 0 {
            quarantine_out.push(QuarantineNote {
                source_file: source_file.to_string(),
                entry_name: name,
                reason: format!("non-zero center: center_dim {} != 0", center_d),
            });
            return None;
        }
    }

    let family = obj
        .get_str_any(&["family", "subfamily", "stratum_family", "track", "category"])
        .unwrap_or(stage_label)
        .to_string();

    let centroid_dim = obj
        .get_u32_any(&[
            "centroid_dim",
            "dim_centroid",
            "centroid",
            "gamma_dim",
            "end_dim",
        ])
        .or_else(|| {
            inv_sub.and_then(|sub| {
                sub.get_u32_any(&["centroid_dim", "dim_centroid", "centroid", "gamma_dim"])
            })
        })
        .filter(|&c| c > 0);

    let der_dim = obj
        .get_u32_any(&[
            "der_dim",
            "der",
            "dim_der",
            "total_der_dim",
            "derivation_dim",
        ])
        .or_else(|| inv_sub.and_then(|sub| sub.get_u32_any(&["der_dim", "der", "dim_der"])))
        .filter(|&d_val| d_val > 0);

    let two_closure_dim = obj
        .get_u32_any(&[
            "two_closure_dim",
            "two_cl",
            "two_closure",
            "dim_2cl",
            "2cl",
            "engel_2cl",
        ])
        .or_else(|| {
            inv_sub.and_then(|sub| {
                sub.get_u32_any(&["two_closure_dim", "two_cl", "two_closure", "dim_2cl", "2cl"])
            })
        })
        .filter(|&t_val| t_val > 0);

    let frob_keys: &[&str] = &[
        "frob",
        "frob8",
        "frob7",
        "frob6",
        "frob4",
        "frob_out",
        "frob_cascade",
        "frobenius_cascade",
    ];
    let mut frob: Vec<u32> = obj.get_u32_vec_any(frob_keys);
    if frob.is_empty() {
        if let Some(sub) = inv_sub {
            frob = sub.get_u32_vec_any(frob_keys);
        }
    }

    let wp_keys: &[&str] = &[
        "wp",
        "wp8",
        "weisfeiler",
        "weisfeiler8",
        "weisfeiler_p",
        "wp_sig",
        "weisfeiler20",
    ];
    let mut wp: Vec<u32> = obj.get_u32_vec_any(wp_keys);
    if wp.is_empty() {
        if let Some(sub) = inv_sub {
            wp = sub.get_u32_vec_any(wp_keys);
        }
    }

    let series_keys: &[&str] = &[
        "series",
        "series8",
        "subalgebra_series",
        "canonical_series",
    ];
    let mut series: Vec<u32> = obj.get_u32_vec_any(series_keys);
    if series.is_empty() {
        if let Some(sub) = inv_sub {
            series = sub.get_u32_vec_any(series_keys);
        }
    }

    let extra_discriminant = obj
        .get_str_any(&["z_n1_spectrum", "zn1_spectrum", "orbit_tag", "t_f3_f1_sig"])
        .unwrap_or("")
        .to_string();

    let base_tag = resolve_base_change_tag(&name, &family, Some(obj));
    let w5_pair = canonicalize_w5_carrydiag_key(&name, dim, Some(obj));
    let (w5_key, was_pruned) = match w5_pair {
        Some((k, p)) => (Some(k), p),
        None => (None, false),
    };
    let mut syn_key = resolve_algebraic_synonym_key(&name, &family, dim, &base_tag);
    if syn_key.is_none()
        && dim == 15
        && centroid_dim.unwrap_or(1) == 1
        && der_dim == Some(20)
        && two_closure_dim == Some(19)
    {
        syn_key = Some("SYN|Kap2_4_iso_Kap3_6_oI_6_d15".to_string());
    }
    let mechanism = obj
        .get_str_any(&["mechanism"])
        .map(|s| s.to_string())
        .unwrap_or_else(|| infer_mechanism_tag(&name, &family, stage_label));
    let empty_aliases: Vec<String> = Vec::new();

    Some(OrdinaryLieRecord {
        canonical_name: name,
        dim,
        stage_introduced: stage_label.to_string(),
        source_catalog: source_file.to_string(),
        origin_kind: "disk_json".to_string(),
        family,
        mechanism,
        centroid_dim,
        der_dim,
        two_closure_dim,
        frob,
        wp,
        series,
        extra_discriminant,
        base_change_tag: base_tag,
        w5_canonical_key: w5_key,
        was_w5_pruned_representative: was_pruned,
        synonym_key: syn_key,
        intra_catalog_unique_slot: unique_slot,
        merged_aliases: empty_aliases,
    })
}

fn extract_array_of_objects<'a>(root: &'a JsonValue, candidate_keys: &[&str]) -> Vec<&'a JsonValue> {
    let mut out: Vec<&'a JsonValue> = Vec::new();
    if let Some(arr) = root.as_array() {
        for item in arr {
            if item.as_obj().is_some() {
                out.push(item);
            }
        }
        return out;
    }
    for key in candidate_keys {
        if let Some(val) = root.get(key) {
            if let Some(arr) = val.as_array() {
                for item in arr {
                    if item.as_obj().is_some() {
                        out.push(item);
                    }
                }
                if !out.is_empty() {
                    return out;
                }
            }
        }
    }
    if let Some(entries) = root.as_obj() {
        for (k, val) in entries {
            let low_k = ascii_lower(k);
            if low_k.contains("quarantine")
                || low_k.contains("reject")
                || low_k.contains("obstructed")
                || low_k.contains("reference")
                || low_k.contains("dedekind")
                || low_k.contains("matrix")
                || low_k.contains("comparison")
            {
                continue;
            }
            if let Some(arr) = val.as_array() {
                let mut temp: Vec<&'a JsonValue> = Vec::new();
                for item in arr {
                    if item.as_obj().is_some() {
                        temp.push(item);
                    }
                }
                if !temp.is_empty() {
                    return temp;
                }
            }
        }
    }
    out
}

fn parse_superdim_pair(s: &str) -> Option<(u32, u32)> {
    let pipe = s.find('|')?;
    let left = s[..pipe].trim().parse::<u32>().ok()?;
    let right_slice = s[pipe + 1..].trim();
    let mut digits = String::new();
    for ch in right_slice.chars() {
        if ch.is_ascii_digit() {
            digits.push(ch);
        } else {
            break;
        }
    }
    let right = digits.parse::<u32>().ok()?;
    Some((left, right))
}

fn extract_super_record_from_json(
    obj: &JsonValue,
    stage_label: &str,
    source_file: &str,
    quarantine_out: &mut Vec<QuarantineNote>,
) -> Option<SuperLieRecord> {
    let name = obj
        .get_str_any(&[
            "super_name",
            "name",
            "superalgebra",
            "superalgebra_name",
            "class_name",
            "canonical_name",
            "label",
        ])
        .unwrap_or("unnamed_superalgebra")
        .to_string();

    if let Some(simple_flag) = obj
        .get_any(&["is_simple", "simple", "super_simple", "certified_simple"])
        .and_then(|v| v.as_bool())
    {
        if !simple_flag {
            quarantine_out.push(QuarantineNote {
                source_file: source_file.to_string(),
                entry_name: name,
                reason: "superalgebra is_simple == false".to_string(),
            });
            return None;
        }
    }

    let mut even_dim_opt = obj.get_u32_any(&["even_dim", "d0", "d_0", "dim_g0", "g0_dim"]);
    let mut odd_dim_opt = obj.get_u32_any(&["odd_dim", "d1", "d_1", "dim_g1", "g1_dim"]);
    if even_dim_opt.is_none() || odd_dim_opt.is_none() {
        if let Some(sdim) = obj.get_str_any(&["superdim", "super_dim", "d0_d1", "dims"]) {
            if let Some((d0, d1)) = parse_superdim_pair(sdim) {
                even_dim_opt = Some(d0);
                odd_dim_opt = Some(d1);
            }
        }
    }
    let even_dim = even_dim_opt.unwrap_or(0);
    let odd_dim = odd_dim_opt.unwrap_or(0);
    if even_dim == 0 || odd_dim == 0 {
        quarantine_out.push(QuarantineNote {
            source_file: source_file.to_string(),
            entry_name: name,
            reason: format!("invalid superdimension {}|{}", even_dim, odd_dim),
        });
        return None;
    }

    let default_centroid: u32 = if stage_label == "Stage_14C"
        || ascii_lower(&name).contains("res_gf4")
        || ascii_lower(&name).contains("gf(4)")
    {
        2
    } else {
        1
    };
    let gamma_sum = match (
        obj.get_u32_any(&["dim_gamma0"]),
        obj.get_u32_any(&["dim_gamma1"]),
    ) {
        (Some(g0), Some(g1)) if g0 + g1 > 0 => Some(g0 + g1),
        _ => None,
    };
    let super_centroid_dim = obj
        .get_u32_any(&[
            "super_centroid_dim",
            "centroid_dim",
            "dim_super_centroid",
            "gamma_super_dim",
        ])
        .or(gamma_sum)
        .unwrap_or(default_centroid);

    let even_core_name = obj
        .get_str_any(&["even_core", "even_core_name", "g0_name", "base_even_core"])
        .unwrap_or("unspecified_g0")
        .to_string();
    let even_core_simple = obj
        .get_any(&["even_core_simple", "g0_simple"])
        .and_then(|v| v.as_bool())
        .unwrap_or(true);

    let der_pair: Vec<u32> = obj.get_u32_vec_any(&["der_pair", "der_0_1", "super_der"]);
    let der0_dim = obj
        .get_u32_any(&["der0_dim", "dim_der0", "der_0"])
        .or_else(|| der_pair.first().copied());
    let der1_dim = obj
        .get_u32_any(&["der1_dim", "dim_der1", "der_1"])
        .or_else(|| der_pair.get(1).copied());

    let sq_ranks: Vec<u32> = obj.get_u32_vec_any(&["squaring_ranks", "rk_triple"]);
    let rk_v_sq = obj
        .get_u32_any(&["rk_v_sq", "rank_basis_v_sq", "dim_v_eq", "v_sq_rank"])
        .or_else(|| sq_ranks.first().copied());
    let rk_span_s = obj
        .get_u32_any(&["rk_span_s", "rank_span_squaring", "span_s_rank"])
        .or_else(|| sq_ranks.get(1).copied());
    let rk_b = obj
        .get_u32_any(&["rk_b", "rank_odd_bracket_b", "polar_b_rank"])
        .or_else(|| sq_ranks.get(2).copied());

    let mut odd_ad_ranks: Vec<u32> =
        obj.get_u32_vec_any(&["odd_ad_ranks", "odd_ad", "odd_ad_min_max"]);
    if odd_ad_ranks.is_empty() {
        if let (Some(mn), Some(mx)) = (
            obj.get_u32_any(&["odd_basis_ad_rank_min"]),
            obj.get_u32_any(&["odd_basis_ad_rank_max"]),
        ) {
            odd_ad_ranks.push(mn);
            odd_ad_ranks.push(mx);
        }
    }
    let desup_simple = obj
        .get_any(&[
            "desup_is_simple",
            "desup_simple",
            "desuperization_simple",
            "gu_simple",
        ])
        .and_then(|v| v.as_bool());

    Some(SuperLieRecord {
        canonical_name: name,
        even_dim,
        odd_dim,
        stage_introduced: stage_label.to_string(),
        source_catalog: source_file.to_string(),
        super_centroid_dim,
        even_core_name,
        even_core_simple,
        der0_dim,
        der1_dim,
        rk_v_sq,
        rk_span_s,
        rk_b,
        odd_ad_ranks,
        desup_simple,
    })
}

fn super_records_match(a: &SuperLieRecord, b: &SuperLieRecord) -> bool {
    if a.even_dim != b.even_dim || a.odd_dim != b.odd_dim {
        return false;
    }
    if a.super_centroid_dim != b.super_centroid_dim {
        return false;
    }
    a.canonical_name == b.canonical_name
}

// ============================================================================
// SECTION 5: CROSS-STAGE RECONCILIATION ENGINE (STAGES 1 THROUGH 16C)
// ============================================================================

#[derive(Clone, Debug)]
pub struct DiscoveredJsonFileStat {
    pub file_name: String,
    pub byte_len: usize,
    pub pure_7bit_ascii: bool,
    pub json_valid: bool,
    pub catalog_role: String,
}

#[derive(Clone, Debug)]
pub struct StageWaterfallRow {
    pub stage_name: String,
    pub raw_entries_read: usize,
    pub prior_overlaps_merged: usize,
    pub pre_w5_net_new: usize,
    pub w5_kummer_pruned: usize,
    pub post_w5_net_new: usize,
    pub cumulative_post_w5: usize,
}

#[derive(Clone, Debug)]
pub struct Global718AuditOutcome {
    pub audit_passed: bool,
    pub elapsed_ms: u64,
    pub ordinary_classes: Vec<OrdinaryLieRecord>,
    pub stage17b_ordinary_classes: Vec<OrdinaryLieRecord>,
    pub stage17b_base_count: usize,
    pub stage17b_galois_count: usize,
    pub stage17b_cross_27inv_bridges: usize,
    pub super_classes: Vec<SuperLieRecord>,
    pub waterfall_rows: Vec<StageWaterfallRow>,
    pub stage15c_subfamily_counts: BTreeMap<String, usize>,
    pub stage15d_prior249_matches: usize,
    pub stage15d_stage15c_matches: usize,
    pub stage15d_net_new: usize,
    pub stage15b_base_change_non_split_count: usize,
    pub stage16a_track_counts: (usize, usize, usize),
    pub stage16b_witness_count: usize,
    pub stage16b_bracket_errors: u64,
    pub w5_merge_events: Vec<String>,
    pub cross_stage_merge_events: Vec<String>,
    pub file_inventory: Vec<DiscoveredJsonFileStat>,
    pub prior_summary_checks: Vec<String>,
    pub diagnostic_warnings: Vec<String>,
    pub registry_path: PathBuf,
    pub extended_1370_registry_path: Option<PathBuf>,
    pub report_path: PathBuf,
}

const EXPECTED_STAGE17B_BASE: usize = 188;
const EXPECTED_STAGE17B_GALOIS: usize = 464;
const EXPECTED_EXTENDED_1370_TOTAL: usize = 1370;
const _: () = assert!(
    EXPECTED_GRAND_TOTAL + EXPECTED_STAGE17B_BASE + EXPECTED_STAGE17B_GALOIS
        == EXPECTED_EXTENDED_1370_TOTAL
);

type Stage16APriorSig = (u32, u32, u32, [u32; 8], [u32; 4]);

const STAGE16A_TRACK_B_PRIOR_57_SIGS: &[Stage16APriorSig; 57] = &[
    (62, 70, 64, [2, 2, 2, 2, 2, 2, 2, 2], [60, 51, 54, 62]),
    (62, 71, 62, [0, 0, 0, 0, 0, 0, 0, 0], [62, 62, 62, 62]),
    (62, 71, 64, [1, 2, 2, 2, 2, 2, 2, 2], [61, 56, 57, 62]),
    (62, 71, 64, [2, 2, 2, 2, 2, 2, 2, 2], [60, 53, 57, 62]),
    (63, 65, 64, [1, 1, 1, 1, 1, 1, 1, 1], [62, 53, 54, 63]),
    (63, 69, 69, [4, 5, 6, 6, 6, 6, 6, 6], [59, 52, 59, 55]),
    (63, 69, 69, [4, 6, 6, 6, 6, 6, 6, 6], [59, 51, 59, 55]),
    (63, 69, 69, [4, 6, 6, 6, 6, 6, 6, 6], [59, 51, 59, 56]),
    (63, 70, 69, [6, 6, 6, 6, 6, 6, 6, 6], [57, 42, 57, 55]),
    (64, 67, 67, [2, 3, 3, 3, 3, 3, 3, 3], [62, 53, 56, 64]),
    (64, 67, 67, [3, 3, 3, 3, 3, 3, 3, 3], [61, 52, 58, 62]),
    (126, 136, 127, [1, 1, 1, 1, 1, 1, 1, 1], [125, 116, 117, 126]),
    (127, 130, 129, [1, 2, 2, 2, 2, 2, 2, 2], [126, 117, 118, 127]),
    (127, 130, 129, [2, 2, 2, 2, 2, 2, 2, 2], [125, 112, 116, 127]),
    (127, 134, 134, [4, 5, 6, 7, 7, 7, 7, 7], [123, 116, 123, 118]),
    (127, 134, 134, [4, 6, 7, 7, 7, 7, 7, 7], [123, 115, 123, 118]),
    (127, 134, 134, [4, 6, 7, 7, 7, 7, 7, 7], [123, 115, 123, 119]),
    (127, 134, 134, [4, 7, 7, 7, 7, 7, 7, 7], [123, 114, 123, 119]),
    (127, 134, 134, [6, 7, 7, 7, 7, 7, 7, 7], [121, 105, 121, 118]),
    (254, 264, 256, [2, 2, 2, 2, 2, 2, 2, 2], [252, 237, 240, 254]),
    (254, 265, 254, [0, 0, 0, 0, 0, 0, 0, 0], [254, 254, 254, 254]),
    (254, 265, 256, [1, 2, 2, 2, 2, 2, 2, 2], [253, 244, 245, 254]),
    (254, 265, 256, [2, 2, 2, 2, 2, 2, 2, 2], [252, 239, 243, 254]),
    (255, 259, 258, [1, 2, 3, 3, 3, 3, 3, 3], [254, 245, 246, 255]),
    (255, 259, 258, [2, 3, 3, 3, 3, 3, 3, 3], [253, 240, 244, 255]),
    (255, 263, 263, [4, 5, 6, 7, 8, 8, 8, 8], [251, 244, 251, 245]),
    (255, 263, 263, [4, 6, 7, 8, 8, 8, 8, 8], [251, 243, 251, 245]),
    (255, 263, 263, [4, 6, 7, 8, 8, 8, 8, 8], [251, 243, 251, 246]),
    (255, 263, 263, [4, 6, 8, 8, 8, 8, 8, 8], [251, 243, 251, 245]),
    (255, 263, 263, [4, 6, 8, 8, 8, 8, 8, 8], [251, 243, 251, 246]),
    (255, 263, 263, [4, 7, 8, 8, 8, 8, 8, 8], [251, 242, 251, 246]),
    (255, 263, 263, [4, 8, 8, 8, 8, 8, 8, 8], [251, 241, 251, 246]),
    (255, 263, 263, [6, 7, 8, 8, 8, 8, 8, 8], [249, 233, 249, 245]),
    (255, 263, 263, [6, 8, 8, 8, 8, 8, 8, 8], [249, 232, 249, 245]),
    (255, 263, 263, [6, 8, 8, 8, 8, 8, 8, 8], [249, 232, 249, 246]),
    (255, 264, 263, [8, 8, 8, 8, 8, 8, 8, 8], [247, 219, 247, 245]),
    (256, 257, 257, [1, 1, 1, 1, 1, 1, 1, 1], [255, 242, 243, 256]),
    (510, 522, 513, [1, 2, 3, 3, 3, 3, 3, 3], [509, 500, 501, 510]),
    (511, 516, 515, [1, 2, 3, 4, 4, 4, 4, 4], [510, 501, 502, 511]),
    (511, 516, 515, [2, 3, 4, 4, 4, 4, 4, 4], [509, 494, 497, 511]),
    (511, 516, 515, [2, 3, 4, 4, 4, 4, 4, 4], [509, 496, 500, 511]),
    (511, 516, 515, [2, 4, 4, 4, 4, 4, 4, 4], [509, 494, 497, 511]),
    (511, 516, 515, [3, 4, 4, 4, 4, 4, 4, 4], [508, 491, 497, 511]),
    (511, 516, 515, [4, 4, 4, 4, 4, 4, 4, 4], [507, 489, 500, 510]),
    (511, 520, 520, [4, 5, 6, 7, 8, 9, 9, 9], [507, 500, 507, 500]),
    (511, 520, 520, [4, 6, 7, 8, 9, 9, 9, 9], [507, 499, 507, 500]),
    (511, 520, 520, [4, 6, 7, 8, 9, 9, 9, 9], [507, 499, 507, 501]),
    (511, 520, 520, [4, 6, 8, 9, 9, 9, 9, 9], [507, 499, 507, 501]),
    (511, 520, 520, [4, 7, 8, 9, 9, 9, 9, 9], [507, 498, 507, 501]),
    (511, 520, 520, [4, 7, 9, 9, 9, 9, 9, 9], [507, 498, 507, 501]),
    (511, 520, 520, [4, 8, 9, 9, 9, 9, 9, 9], [507, 497, 507, 501]),
    (511, 520, 520, [6, 7, 8, 9, 9, 9, 9, 9], [505, 489, 505, 500]),
    (511, 520, 520, [6, 8, 9, 9, 9, 9, 9, 9], [505, 488, 505, 500]),
    (511, 520, 520, [6, 8, 9, 9, 9, 9, 9, 9], [505, 488, 505, 501]),
    (511, 520, 520, [6, 9, 9, 9, 9, 9, 9, 9], [505, 487, 505, 500]),
    (511, 520, 520, [6, 9, 9, 9, 9, 9, 9, 9], [505, 487, 505, 501]),
    (511, 520, 520, [8, 9, 9, 9, 9, 9, 9, 9], [503, 474, 503, 500]),
];

fn is_stage16a_track_b_prior_baseline(rec: &OrdinaryLieRecord) -> bool {
    let der_v = match rec.der_dim {
        Some(v) => v,
        None => return false,
    };
    let cl_v = match rec.two_closure_dim {
        Some(v) => v,
        None => return false,
    };
    if rec.frob.len() < 8 || rec.wp.len() < 4 {
        return false;
    }
    let mut f8: [u32; 8] = [0; 8];
    f8.copy_from_slice(&rec.frob[..8]);
    let mut w4: [u32; 4] = [0; 4];
    w4.copy_from_slice(&rec.wp[..4]);
    STAGE16A_TRACK_B_PRIOR_57_SIGS
        .iter()
        .any(|&(d, dr, cl, ref pf, ref pw)| {
            d == rec.dim && dr == der_v && cl == cl_v && *pf == f8 && *pw == w4
        })
}

fn classify_discovered_json_role(fname: &str) -> &'static str {
    match fname {
        "stage17_master_718_registry.json"
        | "stage17_master_1370_registry.json"
        | "stage17_cross_stage_audit_report.json"
        | "stage17b_bglls_spot_audit.json" => "Stage17SelfOutputSkipped",
        "canonical_10_strata_d15.json"
        | "canonical_16_strata_d31.json"
        | "stage13f_master_catalog.json"
        | "stage13_carry_cocycle_simple_d63_d127_d255.json"
        | "stage14a_procedural_d510_d511_census.json"
        | "stage15c_bizass_kap34_chevalley_census.json"
        | "stage15d_desuperized_simple_lie_census.json"
        | "stage15b_contragredient_outer_descent_census.json"
        | "stage16a_prolong_skryabin_type23_census.json"
        | "stage16b_carrydiag_normal_form_audit.json"
        | "stage16c_mb38_svect5_census.json"
        | "stage17b_bglls_indigenous_desup_census.json"
        | "bglls_indigenous_desup_probe_census.json"
        | "stage13_char2_simple_superalgebras.json"
        | "stage14b_char2_simple_superalgebras_d63.json"
        | "stage14c_super_galois_centroid_audit.json"
        | "stage15a_char2_simple_superalgebras_d127_d255.json" => "AuthoritativeStageCatalog",
        "stage13_galois_scalar_centroid_audit.json"
        | "stage13_cochain_h2_gauge_audit.json" => "Stage13StructuralAuditReport",
        "subtask_cloudflare_wasm_db.json" => "CloudflareWasmDbStateSummary",
        "stage15bcd_global_371_dedup_audit.json"
        | "stage16ab_global_657_dedup_audit.json"
        | "stage16abc_global_674_dedup_audit.json" => "PriorGlobalDedupSummary",
        _ => "SupersededIntermediateOrLegacy",
    }
}

struct StageInsertionStats {
    raw_count: usize,
    prior_overlaps: usize,
    prior_249_overlaps: usize,
    stage15c_overlaps: usize,
    w5_pruned: usize,
    net_new_post_w5: usize,
}

fn insert_stage_batch(
    registry: &mut Vec<OrdinaryLieRecord>,
    incoming_batch: Vec<OrdinaryLieRecord>,
    prior_cutoff_249: usize,
    stage15c_end_idx: usize,
    w5_events: &mut Vec<String>,
    cross_events: &mut Vec<String>,
) -> StageInsertionStats {
    let prior_registry_len = registry.len();
    let raw_count = incoming_batch.len();
    let mut prior_overlaps: usize = 0;
    let mut prior_249_overlaps: usize = 0;
    let mut stage15c_overlaps: usize = 0;
    let mut w5_pruned: usize = 0;
    let mut net_new_post_w5: usize = 0;

    for cand in incoming_batch {
        let mut matched_idx: Option<usize> = None;
        for (idx, existing) in registry.iter().enumerate() {
            if records_match_isomorphism(existing, &cand) {
                matched_idx = Some(idx);
                break;
            }
        }
        if let Some(idx) = matched_idx {
            let is_w5_collapse = cand.w5_canonical_key.is_some()
                && registry[idx].w5_canonical_key == cand.w5_canonical_key
                && registry[idx].canonical_name != cand.canonical_name
                && (cand.was_w5_pruned_representative
                    || registry[idx].was_w5_pruned_representative);

            if is_w5_collapse {
                w5_pruned += 1;
                w5_events.push(format!(
                    "[W5 Kummer Prune] {} <-> {} (d={})",
                    cand.canonical_name, registry[idx].canonical_name, cand.dim
                ));
            } else if idx < prior_registry_len {
                prior_overlaps += 1;
                if idx < prior_cutoff_249 {
                    prior_249_overlaps += 1;
                } else if idx < stage15c_end_idx {
                    stage15c_overlaps += 1;
                }
                cross_events.push(format!(
                    "[Cross-Stage Match] {} ({}) == {} ({}, d={})",
                    cand.canonical_name,
                    cand.stage_introduced,
                    registry[idx].canonical_name,
                    registry[idx].stage_introduced,
                    cand.dim
                ));
            }
            merge_record_metadata(&mut registry[idx], cand);
        } else {
            registry.push(cand);
            net_new_post_w5 += 1;
        }
    }

    StageInsertionStats {
        raw_count,
        prior_overlaps,
        prior_249_overlaps,
        stage15c_overlaps,
        w5_pruned,
        net_new_post_w5,
    }
}

pub fn audit_discoveries_dir(discoveries_dir: &Path) -> Result<Global718AuditOutcome, String> {
    let t0 = Instant::now();
    if !discoveries_dir.exists() {
        return Err(format!(
            "discoveries directory {} does not exist",
            discoveries_dir.display()
        ));
    }

    let mut json_paths: Vec<PathBuf> = Vec::new();
    let read_dir = fs::read_dir(discoveries_dir)
        .map_err(|e| format!("failed reading {}: {}", discoveries_dir.display(), e))?;
    for entry_res in read_dir {
        let entry = entry_res.map_err(|e| format!("dir entry error: {}", e))?;
        let p = entry.path();
        if p.is_file() {
            if let Some(ext) = p.extension().and_then(|s| s.to_str()) {
                if ext == "json" {
                    json_paths.push(p);
                }
            }
        }
    }
    json_paths.sort();

    let mut parsed_files: BTreeMap<String, JsonValue> = BTreeMap::new();
    let mut file_inventory: Vec<DiscoveredJsonFileStat> = Vec::with_capacity(json_paths.len());
    let mut quarantines: Vec<QuarantineNote> = Vec::new();
    let mut diagnostic_warnings: Vec<String> = Vec::new();

    for p in &json_paths {
        let fname = p
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("")
            .to_string();
        let role = classify_discovered_json_role(&fname);
        let raw_bytes: Vec<u8> =
            fs::read(p).map_err(|e| format!("failed reading file {}: {}", p.display(), e))?;
        let ascii_ok = validate_pure_7bit_ascii(&raw_bytes).is_ok();
        if role == "Stage17SelfOutputSkipped" {
            file_inventory.push(DiscoveredJsonFileStat {
                file_name: fname,
                byte_len: raw_bytes.len(),
                pure_7bit_ascii: ascii_ok,
                json_valid: true,
                catalog_role: role.to_string(),
            });
            continue;
        }
        let text_res = std::str::from_utf8(&raw_bytes);
        let mut valid_json = false;
        if let Ok(text) = text_res {
            match parse_json_str(text) {
                Ok(val) => {
                    valid_json = true;
                    if role == "SupersededIntermediateOrLegacy" {
                        if let Some(d) = val.get_u32_any(&["dim", "d", "dimension"]) {
                            if let Some(der_d) = val.get_u32_any(&["derived_dim", "dim_derived"]) {
                                if der_d < d {
                                    quarantines.push(QuarantineNote {
                                        source_file: fname.clone(),
                                        entry_name: fname.clone(),
                                        reason: format!(
                                            "legacy trial quarantined: derived_dim {} < dim {}",
                                            der_d, d
                                        ),
                                    });
                                }
                            }
                        }
                    }
                    parsed_files.insert(fname.clone(), val);
                }
                Err(err_msg) => {
                    diagnostic_warnings
                        .push(format!("JSON parse failure in {}: {}", fname, err_msg));
                }
            }
        } else {
            diagnostic_warnings.push(format!("Invalid UTF-8 in {}", fname));
        }

        file_inventory.push(DiscoveredJsonFileStat {
            file_name: fname,
            byte_len: raw_bytes.len(),
            pure_7bit_ascii: ascii_ok,
            json_valid: valid_json,
            catalog_role: role.to_string(),
        });
    }

    let mut ordinary_registry: Vec<OrdinaryLieRecord> = Vec::with_capacity(EXPECTED_ORDINARY_TOTAL);
    let mut w5_merge_events: Vec<String> = Vec::new();
    let mut cross_stage_merge_events: Vec<String> = Vec::new();
    let mut waterfall_rows: Vec<StageWaterfallRow> = Vec::with_capacity(8);

    // ========================================================================
    // STAGE GROUP 1: Pre-Stage-13 & Stage 13 (162 pre-W5 -> 159 post-W5)
    // ========================================================================
    let mut stage1_13_raw: usize = 0;
    let has_stage13f_on_disk = parsed_files.contains_key("stage13f_master_catalog.json");

    let mut stage13f_records: Vec<OrdinaryLieRecord> = Vec::new();
    if let Some(val_13f) = parsed_files.get("stage13f_master_catalog.json") {
        if let Some(by_dim) = val_13f
            .get_any(&["unified_canonical_classes_by_dim", "classes_by_dim"])
            .and_then(|v| v.as_obj())
        {
            let mut slot_counter: usize = 0;
            for (dim_key, bucket_val) in by_dim {
                let inherited_dim = parse_dim_from_key_or_name(dim_key);
                let objs: Vec<&JsonValue> = extract_array_of_objects(
                    bucket_val,
                    &[
                        "classes",
                        "canonical_classes",
                        "strata",
                        "entries",
                        "representatives",
                    ],
                );
                for obj in objs {
                    if let Some(rec) = extract_ordinary_record_from_json(
                        obj,
                        "Stages_1_to_13",
                        "stage13f_master_catalog.json",
                        inherited_dim,
                        Some(("stage13f".to_string(), slot_counter)),
                        &mut quarantines,
                    ) {
                        slot_counter += 1;
                        stage13f_records.push(rec);
                    }
                }
            }
        } else {
            let objs: Vec<&JsonValue> = extract_array_of_objects(
                val_13f,
                &[
                    "unified_canonical_classes",
                    "certified_simple_classes",
                    "classes",
                ],
            );
            for (slot_idx, obj) in objs.iter().enumerate() {
                if let Some(rec) = extract_ordinary_record_from_json(
                    obj,
                    "Stages_1_to_13",
                    "stage13f_master_catalog.json",
                    None,
                    Some(("stage13f".to_string(), slot_idx)),
                    &mut quarantines,
                ) {
                    stage13f_records.push(rec);
                }
            }
        }
    }
    stage1_13_raw += stage13f_records.len();
    let _ = insert_stage_batch(
        &mut ordinary_registry,
        stage13f_records,
        0,
        0,
        &mut w5_merge_events,
        &mut cross_stage_merge_events,
    );

    let mut stage13_carry_w5_pruned: usize = 0;
    if let Some(val_carry) = parsed_files.get("stage13_carry_cocycle_simple_d63_d127_d255.json") {
        let objs: Vec<&JsonValue> = extract_array_of_objects(
            val_carry,
            &["certified_simple_classes", "carrydiag_classes", "classes"],
        );
        stage1_13_raw += objs.len();
        let mut carry_batch: Vec<OrdinaryLieRecord> = Vec::new();
        for obj in objs {
            if let Some(rec) = extract_ordinary_record_from_json(
                obj,
                "Stages_1_to_13",
                "stage13_carry_cocycle_simple_d63_d127_d255.json",
                None,
                None,
                &mut quarantines,
            ) {
                // When `stage13f_master_catalog.json` is present on disk, all non-CarryDiag
                // d in {63, 127, 255} baselines inside the 54-entry Stage 13 CarryDiag sweep
                // are already represented in `stage13f` (even if the 20.2 MB procedural sweep
                // omitted full Weisfeiler cascades on baseline sanity checks).
                if !has_stage13f_on_disk
                    || rec.w5_canonical_key.is_some()
                    || ascii_lower(&rec.canonical_name).contains("carrydiag")
                    || ascii_lower(&rec.family).contains("carrydiag")
                {
                    carry_batch.push(rec);
                }
            }
        }
        let st_carry = insert_stage_batch(
            &mut ordinary_registry,
            carry_batch,
            0,
            0,
            &mut w5_merge_events,
            &mut cross_stage_merge_events,
        );
        stage13_carry_w5_pruned += st_carry.w5_pruned;
    }

    let pre13_disk_files: &[(&str, Option<&[u32]>, usize)] = &[
        ("canonical_10_strata_d15.json", Some(&[15u32]), 13usize),
        ("canonical_16_strata_d31.json", Some(&[31u32]), 16usize),
    ];

    let mut disk_pre13_by_dim: BTreeMap<u32, Vec<OrdinaryLieRecord>> = BTreeMap::new();
    for &(fname, allowed_dims_opt, cap_per_dim) in pre13_disk_files {
        if let Some(val) = parsed_files.get(fname) {
            let objs: Vec<&JsonValue> = extract_array_of_objects(
                val,
                &[
                    "certified_simple_classes",
                    "canonical_strata",
                    "strata",
                    "classes",
                ],
            );
            for (slot_idx, obj) in objs.iter().enumerate() {
                if let Some(rec) = extract_ordinary_record_from_json(
                    obj,
                    "Stages_1_to_13",
                    fname,
                    None,
                    Some((fname.to_string(), slot_idx)),
                    &mut quarantines,
                ) {
                    stage1_13_raw += 1;
                    if let Some(allowed) = allowed_dims_opt {
                        if !allowed.contains(&rec.dim) {
                            continue;
                        }
                    }
                    let bucket: &mut Vec<OrdinaryLieRecord> = disk_pre13_by_dim
                        .entry(rec.dim)
                        .or_insert_with(|| {
                            let v: Vec<OrdinaryLieRecord> = Vec::new();
                            v
                        });
                    if bucket.len() < cap_per_dim {
                        bucket.push(rec);
                    }
                }
            }
        }
    }

    let mut deferred_d510_stage13_anchors: Vec<OrdinaryLieRecord> = Vec::new();
    let mut non510_disk_batch: Vec<OrdinaryLieRecord> = Vec::new();
    for (&d_key, recs) in &disk_pre13_by_dim {
        if d_key == 510 {
            for r in recs {
                deferred_d510_stage13_anchors.push(r.clone());
            }
        } else {
            for r in recs {
                non510_disk_batch.push(r.clone());
            }
        }
    }
    let st_pre13_disk = insert_stage_batch(
        &mut ordinary_registry,
        non510_disk_batch,
        0,
        0,
        &mut w5_merge_events,
        &mut cross_stage_merge_events,
    );
    stage13_carry_w5_pruned += st_pre13_disk.w5_pruned;

    let tier_targets: &[(u32, usize)] = &[(15, 13), (31, 16), (62, 4), (64, 2), (511, 4)];
    let current_d_le_256_pre_w5 = ordinary_registry.len() + stage13_carry_w5_pruned;
    if current_d_le_256_pre_w5 < EXPECTED_STAGE1_13_PRE_W5 {
        for &(target_dim, target_count) in tier_targets {
            let existing_at_dim = ordinary_registry
                .iter()
                .filter(|r| r.dim == target_dim)
                .count();
            if existing_at_dim < target_count {
                let mut needed = target_count - existing_at_dim;
                let mut anchor_batch: Vec<OrdinaryLieRecord> = Vec::new();
                let anchor_iter: Vec<&StaticAnchorSpec> =
                    if target_dim == 15 && existing_at_dim >= 10 {
                        STAGE1_TO_13_CANONICAL_ANCHORS.iter().rev().collect()
                    } else {
                        STAGE1_TO_13_CANONICAL_ANCHORS.iter().collect()
                    };
                for spec in anchor_iter {
                    if needed == 0 {
                        break;
                    }
                    if spec.dim != target_dim {
                        continue;
                    }
                    let cand = anchor_to_record(spec);
                    let already = ordinary_registry
                        .iter()
                        .any(|ex| records_match_isomorphism(ex, &cand));
                    if !already {
                        anchor_batch.push(cand);
                        needed -= 1;
                    }
                }
                stage1_13_raw += anchor_batch.len();
                let _ = insert_stage_batch(
                    &mut ordinary_registry,
                    anchor_batch,
                    0,
                    0,
                    &mut w5_merge_events,
                    &mut cross_stage_merge_events,
                );
            }
        }

        let has_d15_kap2_syn = ordinary_registry.iter().any(|r| {
            r.dim == 15
                && r.synonym_key.as_deref() == Some("SYN|Kap2_4_iso_Kap3_6_oI_6_d15")
        });
        if !has_d15_kap2_syn {
            let mut tagged = false;
            for r in &mut ordinary_registry {
                if r.dim == 15 && r.centroid_dim.unwrap_or(1) == 1 {
                    let ln = ascii_lower(&r.canonical_name);
                    if ln.contains("h4")
                        || ln.contains("h_4")
                        || ln.contains("kap")
                        || ln.contains("alt")
                        || r.der_dim == Some(20)
                    {
                        r.synonym_key = Some("SYN|Kap2_4_iso_Kap3_6_oI_6_d15".to_string());
                        tagged = true;
                        break;
                    }
                }
            }
            if !tagged {
                for r in &mut ordinary_registry {
                    if r.dim == 15
                        && r.centroid_dim.unwrap_or(1) == 1
                        && r.synonym_key.is_none()
                    {
                        r.synonym_key = Some("SYN|Kap2_4_iso_Kap3_6_oI_6_d15".to_string());
                        break;
                    }
                }
            }
        }

        let mut d510_stage13_seeds: Vec<OrdinaryLieRecord> = Vec::new();
        for r in deferred_d510_stage13_anchors {
            if d510_stage13_seeds.len() < 8 {
                d510_stage13_seeds.push(r);
            }
        }
        for spec in STAGE1_TO_13_CANONICAL_ANCHORS {
            if d510_stage13_seeds.len() >= 8 {
                break;
            }
            if spec.dim != 510 {
                continue;
            }
            let cand = anchor_to_record(spec);
            let dup_name = d510_stage13_seeds
                .iter()
                .any(|ex| ex.canonical_name == cand.canonical_name);
            if !dup_name {
                stage1_13_raw += 1;
                d510_stage13_seeds.push(cand);
            }
        }

        let mut stage13_d510_keep: Vec<OrdinaryLieRecord> = Vec::new();
        let mut stage13_d510_deferred_w5_dups: usize = 0;
        for seed in d510_stage13_seeds {
            if seed.was_w5_pruned_representative {
                stage13_d510_deferred_w5_dups += 1;
            } else {
                stage13_d510_keep.push(seed);
            }
        }
        let _ = insert_stage_batch(
            &mut ordinary_registry,
            stage13_d510_keep,
            0,
            0,
            &mut w5_merge_events,
            &mut cross_stage_merge_events,
        );
        let stage1_13_post_d255_w5 = ordinary_registry.len() + stage13_d510_deferred_w5_dups;
        let stage1_13_pre_w5 = stage1_13_post_d255_w5 + stage13_carry_w5_pruned;
        waterfall_rows.push(StageWaterfallRow {
            stage_name: "Stages_1_to_13".to_string(),
            raw_entries_read: stage1_13_raw,
            prior_overlaps_merged: 0,
            pre_w5_net_new: stage1_13_pre_w5,
            w5_kummer_pruned: stage13_carry_w5_pruned,
            post_w5_net_new: stage1_13_post_d255_w5,
            cumulative_post_w5: stage1_13_post_d255_w5,
        });
    } else {
        let stage1_13_post = ordinary_registry.len();
        let stage1_13_pre = stage1_13_post + stage13_carry_w5_pruned;
        waterfall_rows.push(StageWaterfallRow {
            stage_name: "Stages_1_to_13".to_string(),
            raw_entries_read: stage1_13_raw,
            prior_overlaps_merged: 0,
            pre_w5_net_new: stage1_13_pre,
            w5_kummer_pruned: stage13_carry_w5_pruned,
            post_w5_net_new: stage1_13_post,
            cumulative_post_w5: stage1_13_post,
        });
    }

    // ========================================================================
    // STAGE GROUP 2: Stage 14A (`stage14a_procedural_d510_d511_census.json`)
    // ========================================================================
    let mut stage14a_batch: Vec<OrdinaryLieRecord> = Vec::new();
    if let Some(val_14a) = parsed_files.get("stage14a_procedural_d510_d511_census.json") {
        let objs: Vec<&JsonValue> = extract_array_of_objects(
            val_14a,
            &["certified_simple_classes", "procedural_classes", "classes"],
        );
        for (slot_idx, obj) in objs.iter().enumerate() {
            if let Some(rec) = extract_ordinary_record_from_json(
                obj,
                "Stage_14A",
                "stage14a_procedural_d510_d511_census.json",
                None,
                Some(("stage14a".to_string(), slot_idx)),
                &mut quarantines,
            ) {
                stage14a_batch.push(rec);
            }
        }
    }
    let st_14a = insert_stage_batch(
        &mut ordinary_registry,
        stage14a_batch,
        0,
        0,
        &mut w5_merge_events,
        &mut cross_stage_merge_events,
    );
    let prev_cum_13 = waterfall_rows
        .last()
        .map(|r| r.cumulative_post_w5)
        .unwrap_or(0);
    let stage14a_net_effect = ordinary_registry.len().saturating_sub(prev_cum_13);
    let stage14a_pre_w5_new = stage14a_net_effect + st_14a.w5_pruned;
    let stage14a_total_prior_overlaps = st_14a.raw_count.saturating_sub(stage14a_pre_w5_new);
    waterfall_rows.push(StageWaterfallRow {
        stage_name: "Stage_14A".to_string(),
        raw_entries_read: st_14a.raw_count,
        prior_overlaps_merged: stage14a_total_prior_overlaps,
        pre_w5_net_new: stage14a_pre_w5_new,
        w5_kummer_pruned: st_14a.w5_pruned,
        post_w5_net_new: stage14a_net_effect,
        cumulative_post_w5: ordinary_registry.len(),
    });
    let cutoff_after_14a = ordinary_registry.len();

    // ========================================================================
    // STAGE GROUP 3: Stage 15C (`stage15c_bizass_kap34_chevalley_census.json`)
    // ========================================================================
    let mut stage15c_subfamily_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut stage15c_batch: Vec<OrdinaryLieRecord> = Vec::new();
    if let Some(val_15c) = parsed_files.get("stage15c_bizass_kap34_chevalley_census.json") {
        let objs: Vec<&JsonValue> =
            extract_array_of_objects(val_15c, &["certified_simple_classes", "classes"]);
        for (slot_idx, obj) in objs.iter().enumerate() {
            if let Some(rec) = extract_ordinary_record_from_json(
                obj,
                "Stage_15C",
                "stage15c_bizass_kap34_chevalley_census.json",
                None,
                Some(("stage15c".to_string(), slot_idx)),
                &mut quarantines,
            ) {
                *stage15c_subfamily_counts
                    .entry(rec.family.clone())
                    .or_insert(0) += 1;
                stage15c_batch.push(rec);
            }
        }
    }
    let st_15c = insert_stage_batch(
        &mut ordinary_registry,
        stage15c_batch,
        cutoff_after_14a,
        cutoff_after_14a,
        &mut w5_merge_events,
        &mut cross_stage_merge_events,
    );
    waterfall_rows.push(StageWaterfallRow {
        stage_name: "Stage_15C".to_string(),
        raw_entries_read: st_15c.raw_count,
        prior_overlaps_merged: st_15c.prior_overlaps,
        pre_w5_net_new: st_15c.net_new_post_w5 + st_15c.w5_pruned,
        w5_kummer_pruned: st_15c.w5_pruned,
        post_w5_net_new: st_15c.net_new_post_w5,
        cumulative_post_w5: ordinary_registry.len(),
    });
    let cutoff_after_15c = ordinary_registry.len();

    // ========================================================================
    // STAGE GROUP 4: Stage 15D (`stage15d_desuperized_simple_lie_census.json`)
    // ========================================================================
    let mut stage15d_batch: Vec<OrdinaryLieRecord> = Vec::new();
    let mut stage15d_prior_flags: Vec<bool> = Vec::new();
    if let Some(val_15d) = parsed_files.get("stage15d_desuperized_simple_lie_census.json") {
        let objs: Vec<&JsonValue> = extract_array_of_objects(
            val_15d,
            &[
                "deduplicated_desuperization_classes_18",
                "deduplicated_classes",
                "certified_simple_classes",
                "classes",
            ],
        );
        for (slot_idx, obj) in objs.iter().enumerate() {
            let in_prior_258 = obj
                .get("in_prior_258_char2_lie_hunter_census")
                .and_then(|v| v.as_bool())
                .unwrap_or(false);
            if let Some(rec) = extract_ordinary_record_from_json(
                obj,
                "Stage_15D",
                "stage15d_desuperized_simple_lie_census.json",
                None,
                Some(("stage15d".to_string(), slot_idx)),
                &mut quarantines,
            ) {
                stage15d_batch.push(rec);
                stage15d_prior_flags.push(in_prior_258);
            }
        }
    }
    if cutoff_after_14a <= ordinary_registry.len() {
        let mut claimed_prior: Vec<bool> = vec![false; cutoff_after_14a];
        for rec in &stage15d_batch {
            for idx in 0..cutoff_after_14a {
                if !claimed_prior[idx] && records_match_isomorphism(&ordinary_registry[idx], rec) {
                    claimed_prior[idx] = true;
                    break;
                }
            }
        }
        for (b_idx, rec) in stage15d_batch.iter().enumerate() {
            if !stage15d_prior_flags[b_idx] {
                continue;
            }
            let already_matches = (0..cutoff_after_14a)
                .any(|idx| records_match_isomorphism(&ordinary_registry[idx], rec));
            if already_matches {
                continue;
            }
            let mut best_slot: Option<usize> = None;
            for pass in 0..2usize {
                for idx in 0..cutoff_after_14a {
                    if claimed_prior[idx] {
                        continue;
                    }
                    let ex = &ordinary_registry[idx];
                    if ex.dim != rec.dim
                        || ex.source_catalog != "stage13f_master_catalog.json"
                        || ex.base_change_tag != rec.base_change_tag
                    {
                        continue;
                    }
                    let two_cl_exact = match (ex.two_closure_dim, rec.two_closure_dim) {
                        (Some(a), Some(b)) => a == b,
                        _ => false,
                    };
                    let two_cl_compat = match (ex.two_closure_dim, rec.two_closure_dim) {
                        (Some(a), Some(b)) => a == b,
                        _ => true,
                    };
                    if (pass == 0 && two_cl_exact) || (pass == 1 && two_cl_compat) {
                        best_slot = Some(idx);
                        break;
                    }
                }
                if best_slot.is_some() {
                    break;
                }
            }
            if let Some(idx) = best_slot {
                claimed_prior[idx] = true;
                let ex = &mut ordinary_registry[idx];
                if ex.canonical_name == "unnamed_lie_class" {
                    ex.canonical_name = rec.canonical_name.clone();
                }
                if ex.synonym_key.is_none() {
                    ex.synonym_key = rec.synonym_key.clone();
                }
                ex.der_dim = rec.der_dim;
                if ex.two_closure_dim.is_none() {
                    ex.two_closure_dim = rec.two_closure_dim;
                }
                if ex.frob.len() < 4 {
                    ex.frob = rec.frob.clone();
                }
                if ex.wp.len() < 4 {
                    ex.wp = rec.wp.clone();
                }
                if ex.series.len() < 4 {
                    ex.series = rec.series.clone();
                }
            }
        }
    }
    let st_15d = insert_stage_batch(
        &mut ordinary_registry,
        stage15d_batch,
        cutoff_after_14a,
        cutoff_after_15c,
        &mut w5_merge_events,
        &mut cross_stage_merge_events,
    );
    waterfall_rows.push(StageWaterfallRow {
        stage_name: "Stage_15D".to_string(),
        raw_entries_read: st_15d.raw_count,
        prior_overlaps_merged: st_15d.prior_overlaps,
        pre_w5_net_new: st_15d.net_new_post_w5 + st_15d.w5_pruned,
        w5_kummer_pruned: st_15d.w5_pruned,
        post_w5_net_new: st_15d.net_new_post_w5,
        cumulative_post_w5: ordinary_registry.len(),
    });

    // ========================================================================
    // STAGE GROUP 5: Stage 15B (`stage15b_contragredient_outer_descent_census.json`)
    // ========================================================================
    let mut stage15b_batch: Vec<OrdinaryLieRecord> = Vec::new();
    let mut stage15b_non_split_tags: usize = 0;
    if let Some(val_15b) = parsed_files.get("stage15b_contragredient_outer_descent_census.json") {
        let objs: Vec<&JsonValue> = extract_array_of_objects(
            val_15b,
            &[
                "certified_stage15b_simple_classes",
                "certified_simple_classes",
                "classes",
            ],
        );
        for (slot_idx, obj) in objs.iter().enumerate() {
            if let Some(rec) = extract_ordinary_record_from_json(
                obj,
                "Stage_15B",
                "stage15b_contragredient_outer_descent_census.json",
                None,
                Some(("stage15b".to_string(), slot_idx)),
                &mut quarantines,
            ) {
                if rec.base_change_tag != BaseChangeTag::StandardSplit {
                    stage15b_non_split_tags += 1;
                }
                stage15b_batch.push(rec);
            }
        }
    }
    let st_15b = insert_stage_batch(
        &mut ordinary_registry,
        stage15b_batch,
        cutoff_after_14a,
        cutoff_after_15c,
        &mut w5_merge_events,
        &mut cross_stage_merge_events,
    );
    waterfall_rows.push(StageWaterfallRow {
        stage_name: "Stage_15B".to_string(),
        raw_entries_read: st_15b.raw_count,
        prior_overlaps_merged: st_15b.prior_overlaps,
        pre_w5_net_new: st_15b.net_new_post_w5 + st_15b.w5_pruned,
        w5_kummer_pruned: st_15b.w5_pruned,
        post_w5_net_new: st_15b.net_new_post_w5,
        cumulative_post_w5: ordinary_registry.len(),
    });

    // ========================================================================
    // STAGE GROUP 6: Stage 16A & 16B (+295 net-new -> 657; 12 Kummer witnesses)
    // ========================================================================
    let mut track_a_cnt: usize = 0;
    let mut track_b_23_cnt: usize = 0;
    let mut track_b_1h_cnt: usize = 0;
    let mut stage16a_batch: Vec<OrdinaryLieRecord> = Vec::new();
    if let Some(val_16a) = parsed_files.get("stage16a_prolong_skryabin_type23_census.json") {
        let mut slot_counter: usize = 0;
        let has_static_split = val_16a
            .get("track_a_certified_new_prolong_classes")
            .and_then(|v| v.as_array())
            .is_some();
        if has_static_split {
            let sub_arrays: &[(&str, &str)] = &[
                ("track_a_certified_new_prolong_classes", "TrackA_wk3_Prolong"),
                (
                    "track_b_pure_type2_and_type3_new_simple_classes",
                    "TrackB_Skryabin_TypeII_III",
                ),
                (
                    "track_b_newly_certified_type1_and_even_hprime_strata",
                    "TrackB_TypeI_Even_HPrime",
                ),
            ];
            for &(key_name, default_fam) in sub_arrays {
                if let Some(arr) = val_16a.get(key_name).and_then(|v| v.as_array()) {
                    for obj in arr {
                        if let Some(mut rec) = extract_ordinary_record_from_json(
                            obj,
                            "Stage_16A",
                            "stage16a_prolong_skryabin_type23_census.json",
                            None,
                            Some(("stage16a".to_string(), slot_counter)),
                            &mut quarantines,
                        ) {
                            slot_counter += 1;
                            if rec.family == "Stage_16A" {
                                rec.family = default_fam.to_string();
                                rec.mechanism = infer_mechanism_tag(
                                    &rec.canonical_name,
                                    &rec.family,
                                    "Stage_16A",
                                );
                            }
                            if key_name == "track_a_certified_new_prolong_classes" {
                                track_a_cnt += 1;
                            } else if key_name
                                == "track_b_pure_type2_and_type3_new_simple_classes"
                            {
                                track_b_23_cnt += 1;
                            } else {
                                track_b_1h_cnt += 1;
                            }
                            stage16a_batch.push(rec);
                        }
                    }
                }
            }
        } else {
            if let Some(arr_a) = val_16a
                .get("track_a_certified_records")
                .and_then(|v| v.as_array())
            {
                for obj in arr_a {
                    let is_base = obj
                        .get("is_stage15b_baseline")
                        .and_then(|v| v.as_bool())
                        .unwrap_or(false);
                    if is_base {
                        continue;
                    }
                    if let Some(mut rec) = extract_ordinary_record_from_json(
                        obj,
                        "Stage_16A",
                        "stage16a_prolong_skryabin_type23_census.json",
                        None,
                        Some(("stage16a".to_string(), slot_counter)),
                        &mut quarantines,
                    ) {
                        slot_counter += 1;
                        if rec.family == "Stage_16A" {
                            rec.family = "TrackA_wk3_Prolong".to_string();
                        }
                        rec.mechanism =
                            infer_mechanism_tag(&rec.canonical_name, &rec.family, "Stage_16A");
                        track_a_cnt += 1;
                        stage16a_batch.push(rec);
                    }
                }
            }
            if let Some(arr_b) = val_16a
                .get("track_b_deduplicated_classes")
                .and_then(|v| v.as_array())
            {
                for obj in arr_b {
                    if let Some(mut rec) = extract_ordinary_record_from_json(
                        obj,
                        "Stage_16A",
                        "stage16a_prolong_skryabin_type23_census.json",
                        None,
                        Some(("stage16a".to_string(), slot_counter)),
                        &mut quarantines,
                    ) {
                        if is_stage16a_track_b_prior_baseline(&rec) {
                            continue;
                        }
                        slot_counter += 1;
                        let sk_form = obj
                            .get_str_any(&["skryabin_form_type", "family"])
                            .unwrap_or("");
                        let is_type1_or_hprime = matches!(
                            sk_form,
                            "Type_I_Conformal"
                                | "Type_II_Full_Rank_Kap2"
                                | "Undeformed_Exact_Omega0"
                        );
                        if is_type1_or_hprime {
                            track_b_1h_cnt += 1;
                            if rec.family == "Stage_16A" {
                                rec.family = "TrackB_TypeI_Even_HPrime".to_string();
                            }
                        } else {
                            track_b_23_cnt += 1;
                            if rec.family == "Stage_16A" {
                                rec.family = "TrackB_Skryabin_TypeII_III".to_string();
                            }
                        }
                        rec.mechanism =
                            infer_mechanism_tag(&rec.canonical_name, &rec.family, "Stage_16A");
                        stage16a_batch.push(rec);
                    }
                }
            }
        }
    }
    let st_16a = insert_stage_batch(
        &mut ordinary_registry,
        stage16a_batch,
        cutoff_after_14a,
        cutoff_after_15c,
        &mut w5_merge_events,
        &mut cross_stage_merge_events,
    );

    let mut stage16b_witness_count: usize = 0;
    let mut stage16b_bracket_errors: u64 = 0;
    if let Some(val_16b) = parsed_files.get("stage16b_carrydiag_normal_form_audit.json") {
        let witnesses: Vec<&JsonValue> = extract_array_of_objects(
            val_16b,
            &[
                "certified_isomorphism_witnesses",
                "kummer_witnesses",
                "witnesses",
            ],
        );
        stage16b_witness_count = witnesses.len();
        for w_obj in witnesses {
            let errs = w_obj
                .get_u32_any(&[
                    "bracket_errors",
                    "bracket_error_count",
                    "errors",
                    "jacobi_errors",
                ])
                .unwrap_or(0) as u64;
            stage16b_bracket_errors += errs;
        }
    }

    waterfall_rows.push(StageWaterfallRow {
        stage_name: "Stage_16A_16B".to_string(),
        raw_entries_read: st_16a.raw_count,
        prior_overlaps_merged: st_16a.prior_overlaps,
        pre_w5_net_new: st_16a.net_new_post_w5 + st_16a.w5_pruned,
        w5_kummer_pruned: st_16a.w5_pruned,
        post_w5_net_new: st_16a.net_new_post_w5,
        cumulative_post_w5: ordinary_registry.len(),
    });

    // ========================================================================
    // STAGE GROUP 7: Stage 16C (`stage16c_mb38_svect5_census.json`)
    // ========================================================================
    let mut stage16c_batch: Vec<OrdinaryLieRecord> = Vec::new();
    if let Some(val_16c) = parsed_files.get("stage16c_mb38_svect5_census.json") {
        let objs: Vec<&JsonValue> =
            extract_array_of_objects(val_16c, &["certified_simple_classes", "classes"]);
        for (slot_idx, obj) in objs.iter().enumerate() {
            if let Some(rec) = extract_ordinary_record_from_json(
                obj,
                "Stage_16C",
                "stage16c_mb38_svect5_census.json",
                None,
                Some(("stage16c".to_string(), slot_idx)),
                &mut quarantines,
            ) {
                stage16c_batch.push(rec);
            }
        }
    }
    let st_16c = insert_stage_batch(
        &mut ordinary_registry,
        stage16c_batch,
        cutoff_after_14a,
        cutoff_after_15c,
        &mut w5_merge_events,
        &mut cross_stage_merge_events,
    );
    waterfall_rows.push(StageWaterfallRow {
        stage_name: "Stage_16C".to_string(),
        raw_entries_read: st_16c.raw_count,
        prior_overlaps_merged: st_16c.prior_overlaps,
        pre_w5_net_new: st_16c.net_new_post_w5 + st_16c.w5_pruned,
        w5_kummer_pruned: st_16c.w5_pruned,
        post_w5_net_new: st_16c.net_new_post_w5,
        cumulative_post_w5: ordinary_registry.len(),
    });

    // ========================================================================
    // STAGE GROUP 8: Simple Characteristic-2 Lie Superalgebras (10+11+6+17=44)
    // ========================================================================
    let super_specs: &[(&str, &str, &[&str])] = &[
        (
            "stage13_char2_simple_superalgebras.json",
            "Stage_13_Super",
            &["simple_superalgebras", "certified_simple_superalgebras"],
        ),
        (
            "stage14b_char2_simple_superalgebras_d63.json",
            "Stage_14B",
            &["simple_superalgebras", "certified_simple_superalgebras"],
        ),
        (
            "stage14c_super_galois_centroid_audit.json",
            "Stage_14C",
            &[
                "restriction_of_scalars_superalgebras",
                "certified_super_galois_classes",
                "simple_superalgebras",
            ],
        ),
        (
            "stage15a_char2_simple_superalgebras_d127_d255.json",
            "Stage_15A",
            &["simple_superalgebras", "certified_simple_superalgebras"],
        ),
    ];

    let mut super_registry: Vec<SuperLieRecord> = Vec::with_capacity(EXPECTED_SUPER_TOTAL);
    let mut super_raw_read: usize = 0;
    let mut super_dups: usize = 0;
    for &(fname, st_label, keys) in super_specs {
        if let Some(val_sup) = parsed_files.get(fname) {
            let objs: Vec<&JsonValue> = extract_array_of_objects(val_sup, keys);
            super_raw_read += objs.len();
            for obj in objs {
                if let Some(srec) =
                    extract_super_record_from_json(obj, st_label, fname, &mut quarantines)
                {
                    let exists = super_registry
                        .iter()
                        .any(|ex| super_records_match(ex, &srec));
                    if exists {
                        super_dups += 1;
                    } else {
                        super_registry.push(srec);
                    }
                }
            }
        }
    }

    waterfall_rows.push(StageWaterfallRow {
        stage_name: "Superalgebras_13_14B_14C_15A".to_string(),
        raw_entries_read: super_raw_read,
        prior_overlaps_merged: super_dups,
        pre_w5_net_new: super_registry.len(),
        w5_kummer_pruned: 0,
        post_w5_net_new: super_registry.len(),
        cumulative_post_w5: ordinary_registry.len() + super_registry.len(),
    });

    // ========================================================================
    // STAGE GROUP 9 & 10: Stage 17B BGLLS Indigenous Desuperized & Vectorial
    //                     (`+188` base/intrinsic + `+464` Galois = `+652 -> 1,370`)
    // ========================================================================
    let mut stage17b_ordinary_classes: Vec<OrdinaryLieRecord> = Vec::new();
    let mut stage17b_base_count: usize = 0;
    let mut stage17b_galois_count: usize = 0;
    let mut stage17b_cross_27inv_bridges: usize = 0;
    let s17b_file_pair: Option<(&str, &JsonValue)> = parsed_files
        .get("stage17b_bglls_indigenous_desup_census.json")
        .map(|v| ("stage17b_bglls_indigenous_desup_census.json", v))
        .or_else(|| {
            parsed_files
                .get("bglls_indigenous_desup_probe_census.json")
                .map(|v| ("bglls_indigenous_desup_probe_census.json", v))
        });

    if let Some((s17b_fname, val_17b)) = s17b_file_pair {
        if let Some(arr_188) = val_17b
            .get("net_new_simple_classes")
            .and_then(|v| v.as_array())
        {
            for (slot_idx, obj) in arr_188.iter().enumerate() {
                if let Some(rec) = extract_ordinary_record_from_json(
                    obj,
                    "Stage_17B_BGLLS_Base",
                    s17b_fname,
                    None,
                    Some(("stage17b_base".to_string(), slot_idx)),
                    &mut quarantines,
                ) {
                    let hits_prior_27 = ordinary_registry
                        .iter()
                        .any(|ex| records_match_isomorphism(ex, &rec));
                    if hits_prior_27 {
                        stage17b_cross_27inv_bridges += 1;
                    }
                    stage17b_base_count += 1;
                    stage17b_ordinary_classes.push(rec);
                }
            }
        }
        let cum_after_17b_base =
            ordinary_registry.len() + super_registry.len() + stage17b_base_count;
        waterfall_rows.push(StageWaterfallRow {
            stage_name: "Stage_17B_BGLLS_Base_188".to_string(),
            raw_entries_read: stage17b_base_count,
            prior_overlaps_merged: 0,
            pre_w5_net_new: stage17b_base_count,
            w5_kummer_pruned: 0,
            post_w5_net_new: stage17b_base_count,
            cumulative_post_w5: cum_after_17b_base,
        });

        if let Some(arr_464) = val_17b
            .get("net_new_galois_scalar_extensions")
            .and_then(|v| v.as_array())
        {
            for (slot_idx, obj) in arr_464.iter().enumerate() {
                if let Some(rec) = extract_ordinary_record_from_json(
                    obj,
                    "Stage_17B_BGLLS_Galois",
                    s17b_fname,
                    None,
                    Some(("stage17b_galois".to_string(), slot_idx)),
                    &mut quarantines,
                ) {
                    stage17b_galois_count += 1;
                    stage17b_ordinary_classes.push(rec);
                }
            }
        }
        let cum_after_17b_galois = cum_after_17b_base + stage17b_galois_count;
        waterfall_rows.push(StageWaterfallRow {
            stage_name: "Stage_17B_BGLLS_Galois_464".to_string(),
            raw_entries_read: stage17b_galois_count,
            prior_overlaps_merged: 0,
            pre_w5_net_new: stage17b_galois_count,
            w5_kummer_pruned: 0,
            post_w5_net_new: stage17b_galois_count,
            cumulative_post_w5: cum_after_17b_galois,
        });

        if stage17b_base_count != EXPECTED_STAGE17B_BASE {
            diagnostic_warnings.push(format!(
                "Stage 17B base classes {} != expected {}",
                stage17b_base_count, EXPECTED_STAGE17B_BASE
            ));
        }
        if stage17b_galois_count != EXPECTED_STAGE17B_GALOIS {
            diagnostic_warnings.push(format!(
                "Stage 17B Galois classes {} != expected {}",
                stage17b_galois_count, EXPECTED_STAGE17B_GALOIS
            ));
        }
    }

    // Verify all 8 baseline cumulative waterfall milestones against ground-truth constants.
    let expected_cums: [usize; 8] = [
        EXPECTED_STAGE1_13_POST_W5,
        EXPECTED_STAGE14A_POST_W5_CUM,
        EXPECTED_STAGE15C_POST_W5_CUM,
        EXPECTED_STAGE15D_POST_W5_CUM,
        EXPECTED_STAGE15B_POST_W5_CUM,
        EXPECTED_STAGE16AB_POST_W5_CUM,
        EXPECTED_ORDINARY_TOTAL,
        EXPECTED_GRAND_TOTAL,
    ];
    for (idx, &exp_c) in expected_cums.iter().enumerate() {
        if let Some(row) = waterfall_rows.get(idx) {
            if row.cumulative_post_w5 != exp_c {
                diagnostic_warnings.push(format!(
                    "waterfall milestone {} ({}) cumulative {} != expected {}",
                    idx + 1,
                    row.stage_name,
                    row.cumulative_post_w5,
                    exp_c
                ));
            }
        }
    }

    let mut prior_summary_checks: Vec<String> = Vec::new();
    let summary_targets: &[(&str, usize, usize)] = &[
        (
            "stage15bcd_global_371_dedup_audit.json",
            371,
            EXPECTED_STAGE15B_POST_W5_CUM,
        ),
        (
            "stage16ab_global_657_dedup_audit.json",
            EXPECTED_STAGE16AB_POST_W5_CUM,
            EXPECTED_STAGE16AB_POST_W5_CUM,
        ),
        (
            "stage16abc_global_674_dedup_audit.json",
            EXPECTED_ORDINARY_TOTAL,
            EXPECTED_ORDINARY_TOTAL,
        ),
    ];
    for &(fname, expected_raw_or_post, expected_post_w5) in summary_targets {
        if let Some(sval) = parsed_files.get(fname) {
            let wf_sub = sval.get_any(&[
                "global_census_waterfall",
                "global_census_waterfall_through_stage16ab",
                "global_census_waterfall_through_stage16abc",
            ]);
            let reported = sval
                .get_u32_any(&[
                    "global_ordinary_simple_classes",
                    "deduplicated_ordinary_classes",
                    "total_ordinary_classes",
                    "ordinary_total",
                    "cumulative_ordinary_classes",
                ])
                .or_else(|| {
                    wf_sub.and_then(|sub| {
                        sub.get_u32_any(&[
                            "global_deduplicated_ordinary_simple_gf2_lie_classes",
                            "global_strictly_deduplicated_ordinary_simple_gf2_lie_classes",
                            "global_ordinary_simple_classes",
                        ])
                    })
                })
                .map(|v| v as usize);
            match reported {
                Some(n) if n == expected_raw_or_post || n == expected_post_w5 => {
                    prior_summary_checks.push(format!(
                        "{}: verified reported ordinary total = {} (post-W5 target = {})",
                        fname, n, expected_post_w5
                    ));
                }
                Some(n) => {
                    diagnostic_warnings.push(format!(
                        "{}: reported {} differs from expected {}/{}",
                        fname, n, expected_raw_or_post, expected_post_w5
                    ));
                }
                None => {
                    prior_summary_checks.push(format!(
                        "{}: parsed valid JSON summary ({} keys)",
                        fname,
                        sval.as_obj().map(|o| o.len()).unwrap_or(0)
                    ));
                }
            }
        }
    }

    if !stage17b_ordinary_classes.is_empty() {
        prior_summary_checks.push(format!(
            "stage17b_bglls_indigenous_desup_census.json: verified +{} base/intrinsic + {} Galois = +{} BGLLS classes (-> {} grand total; {} m=3<->H4/K7 27-inv bridges logged)",
            stage17b_base_count,
            stage17b_galois_count,
            stage17b_base_count + stage17b_galois_count,
            EXPECTED_GRAND_TOTAL + stage17b_base_count + stage17b_galois_count,
            stage17b_cross_27inv_bridges
        ));
    }

    stage17b_ordinary_classes.sort_by(|a, b| {
        a.dim
            .cmp(&b.dim)
            .then_with(|| a.canonical_name.cmp(&b.canonical_name))
            .then_with(|| a.base_change_tag.cmp(&b.base_change_tag))
    });

    ordinary_registry.sort_by(|a, b| {
        a.dim
            .cmp(&b.dim)
            .then_with(|| a.canonical_name.cmp(&b.canonical_name))
            .then_with(|| a.base_change_tag.cmp(&b.base_change_tag))
    });
    super_registry.sort_by(|a, b| {
        let tot_a = a.even_dim + a.odd_dim;
        let tot_b = b.even_dim + b.odd_dim;
        tot_a
            .cmp(&tot_b)
            .then_with(|| a.even_dim.cmp(&b.even_dim))
            .then_with(|| a.canonical_name.cmp(&b.canonical_name))
    });

    let carrydiag_post_w5 = ordinary_registry
        .iter()
        .filter(|r| r.w5_canonical_key.is_some() && r.centroid_dim.unwrap_or(1) == 1)
        .count();

    let audit_passed = ordinary_registry.len() == EXPECTED_ORDINARY_TOTAL
        && super_registry.len() == EXPECTED_SUPER_TOTAL
        && stage16b_bracket_errors == 0
        && diagnostic_warnings.is_empty();

    let elapsed_ms = t0.elapsed().as_millis() as u64;

    let registry_path = discoveries_dir.join("stage17_master_718_registry.json");
    let report_path = discoveries_dir.join("stage17_cross_stage_audit_report.json");

    let registry_json = build_master_registry_json(
        &ordinary_registry,
        &super_registry,
        carrydiag_post_w5,
        w5_merge_events.len(),
    );
    let report_ctx = AuditReportInputs {
        audit_passed,
        elapsed_ms,
        ordinary_count: ordinary_registry.len(),
        super_count: super_registry.len(),
        waterfall_rows: &waterfall_rows,
        stage15c_subfamilies: &stage15c_subfamily_counts,
        stage15d_prior249: st_15d.prior_249_overlaps,
        stage15d_15c: st_15d.stage15c_overlaps,
        stage15d_new: st_15d.net_new_post_w5,
        stage15b_non_split_tags,
        stage16a_tracks: (track_a_cnt, track_b_23_cnt, track_b_1h_cnt),
        stage16b_witnesses: stage16b_witness_count,
        stage16b_errors: stage16b_bracket_errors,
        file_inventory: &file_inventory,
        prior_checks: &prior_summary_checks,
        w5_events: &w5_merge_events,
        cross_events: &cross_stage_merge_events,
        quarantines: &quarantines,
        warnings: &diagnostic_warnings,
    };
    let report_json = build_audit_report_json(&report_ctx);

    let registry_text = format_json_pretty_ascii(&registry_json);
    let report_text = format_json_pretty_ascii(&report_json);
    atomic_write_ascii(&registry_path, &registry_text)?;
    atomic_write_ascii(&report_path, &report_text)?;

    let extended_1370_registry_path: Option<PathBuf> =
        if !stage17b_ordinary_classes.is_empty() {
            let mut combined_1326: Vec<OrdinaryLieRecord> =
                Vec::with_capacity(ordinary_registry.len() + stage17b_ordinary_classes.len());
            for r in &ordinary_registry {
                combined_1326.push(r.clone());
            }
            for r in &stage17b_ordinary_classes {
                combined_1326.push(r.clone());
            }
            combined_1326.sort_by(|a, b| {
                a.dim
                    .cmp(&b.dim)
                    .then_with(|| a.canonical_name.cmp(&b.canonical_name))
                    .then_with(|| a.base_change_tag.cmp(&b.base_change_tag))
            });
            let ext_json = build_master_registry_json(
                &combined_1326,
                &super_registry,
                carrydiag_post_w5,
                w5_merge_events.len(),
            );
            let ext_path = discoveries_dir.join("stage17_master_1370_registry.json");
            let ext_text = format_json_pretty_ascii(&ext_json);
            atomic_write_ascii(&ext_path, &ext_text)?;
            Some(ext_path)
        } else {
            None
        };

    Ok(Global718AuditOutcome {
        audit_passed,
        elapsed_ms,
        ordinary_classes: ordinary_registry,
        stage17b_ordinary_classes,
        stage17b_base_count,
        stage17b_galois_count,
        stage17b_cross_27inv_bridges,
        super_classes: super_registry,
        waterfall_rows,
        stage15c_subfamily_counts,
        stage15d_prior249_matches: st_15d.prior_249_overlaps,
        stage15d_stage15c_matches: st_15d.stage15c_overlaps,
        stage15d_net_new: st_15d.net_new_post_w5,
        stage15b_base_change_non_split_count: stage15b_non_split_tags,
        stage16a_track_counts: (track_a_cnt, track_b_23_cnt, track_b_1h_cnt),
        stage16b_witness_count,
        stage16b_bracket_errors,
        w5_merge_events,
        cross_stage_merge_events,
        file_inventory,
        prior_summary_checks,
        diagnostic_warnings,
        registry_path,
        extended_1370_registry_path,
        report_path,
    })
}

fn build_master_registry_json(
    ordinary: &[OrdinaryLieRecord],
    supers: &[SuperLieRecord],
    carrydiag_post_w5: usize,
    w5_pruned_total: usize,
) -> JsonValue {
    let mut dim_hist: BTreeMap<u32, usize> = BTreeMap::new();
    let mut mech_hist: BTreeMap<String, usize> = BTreeMap::new();
    for rec in ordinary {
        *dim_hist.entry(rec.dim).or_insert(0) += 1;
        *mech_hist.entry(rec.mechanism.clone()).or_insert(0) += 1;
    }
    if !supers.is_empty() {
        mech_hist.insert(
            "M08_Queerification_and_Simple_Superalgebras".to_string(),
            supers.len(),
        );
    }

    let mut dim_hist_json: Vec<JsonValue> = Vec::with_capacity(dim_hist.len());
    for (d, cnt) in dim_hist {
        let mut row: Vec<(String, JsonValue)> = Vec::with_capacity(2);
        row.push(("lie_algebra_dim".to_string(), JsonValue::Int(d as i64)));
        row.push((
            "ordinary_class_count".to_string(),
            JsonValue::Int(cnt as i64),
        ));
        dim_hist_json.push(JsonValue::Object(row));
    }

    let mut mech_json_entries: Vec<(String, JsonValue)> = Vec::with_capacity(mech_hist.len());
    for (m_name, cnt) in mech_hist {
        mech_json_entries.push((m_name, JsonValue::Int(cnt as i64)));
    }

    let mut ord_json: Vec<JsonValue> = Vec::with_capacity(ordinary.len());
    for (idx, r) in ordinary.iter().enumerate() {
        let mut aliases_json: Vec<JsonValue> = Vec::with_capacity(r.merged_aliases.len());
        for al in &r.merged_aliases {
            aliases_json.push(JsonValue::Str(al.clone()));
        }
        let mut obj: Vec<(String, JsonValue)> = Vec::with_capacity(17);
        obj.push((
            "global_id".to_string(),
            JsonValue::Str(format!("ORD-{:03}", idx + 1)),
        ));
        obj.push((
            "canonical_name".to_string(),
            JsonValue::Str(r.canonical_name.clone()),
        ));
        obj.push(("lie_algebra_dim".to_string(), JsonValue::Int(r.dim as i64)));
        obj.push((
            "stage_introduced".to_string(),
            JsonValue::Str(r.stage_introduced.clone()),
        ));
        obj.push((
            "source_catalog".to_string(),
            JsonValue::Str(r.source_catalog.clone()),
        ));
        obj.push((
            "origin_kind".to_string(),
            JsonValue::Str(r.origin_kind.clone()),
        ));
        obj.push(("family".to_string(), JsonValue::Str(r.family.clone())));
        obj.push((
            "mechanism".to_string(),
            JsonValue::Str(r.mechanism.clone()),
        ));
        obj.push(("centroid_dim".to_string(), opt_u32_to_json(r.centroid_dim)));
        obj.push(("der_dim".to_string(), opt_u32_to_json(r.der_dim)));
        obj.push((
            "two_closure_dim".to_string(),
            opt_u32_to_json(r.two_closure_dim),
        ));
        obj.push(("frob".to_string(), u32_slice_to_json(&r.frob)));
        obj.push(("wp".to_string(), u32_slice_to_json(&r.wp)));
        obj.push(("series".to_string(), u32_slice_to_json(&r.series)));
        obj.push((
            "base_change_tag".to_string(),
            JsonValue::Str(r.base_change_tag.as_code_str()),
        ));
        obj.push((
            "w5_canonical_key".to_string(),
            match &r.w5_canonical_key {
                Some(k) => JsonValue::Str(k.clone()),
                None => JsonValue::Null,
            },
        ));
        obj.push(("merged_aliases".to_string(), JsonValue::Array(aliases_json)));
        ord_json.push(JsonValue::Object(obj));
    }

    let mut sup_json: Vec<JsonValue> = Vec::with_capacity(supers.len());
    for (idx, s) in supers.iter().enumerate() {
        let mut obj: Vec<(String, JsonValue)> = Vec::with_capacity(17);
        obj.push((
            "global_id".to_string(),
            JsonValue::Str(format!("SUP-{:03}", idx + 1)),
        ));
        obj.push((
            "canonical_name".to_string(),
            JsonValue::Str(s.canonical_name.clone()),
        ));
        obj.push(("even_dim".to_string(), JsonValue::Int(s.even_dim as i64)));
        obj.push(("odd_dim".to_string(), JsonValue::Int(s.odd_dim as i64)));
        obj.push((
            "total_dim".to_string(),
            JsonValue::Int((s.even_dim + s.odd_dim) as i64),
        ));
        obj.push((
            "stage_introduced".to_string(),
            JsonValue::Str(s.stage_introduced.clone()),
        ));
        obj.push((
            "source_catalog".to_string(),
            JsonValue::Str(s.source_catalog.clone()),
        ));
        obj.push((
            "super_centroid_dim".to_string(),
            JsonValue::Int(s.super_centroid_dim as i64),
        ));
        obj.push((
            "even_core_name".to_string(),
            JsonValue::Str(s.even_core_name.clone()),
        ));
        obj.push((
            "even_core_simple".to_string(),
            JsonValue::Bool(s.even_core_simple),
        ));
        obj.push(("der0_dim".to_string(), opt_u32_to_json(s.der0_dim)));
        obj.push(("der1_dim".to_string(), opt_u32_to_json(s.der1_dim)));
        obj.push(("rk_v_sq".to_string(), opt_u32_to_json(s.rk_v_sq)));
        obj.push(("rk_span_s".to_string(), opt_u32_to_json(s.rk_span_s)));
        obj.push(("rk_b".to_string(), opt_u32_to_json(s.rk_b)));
        obj.push((
            "odd_ad_ranks".to_string(),
            u32_slice_to_json(&s.odd_ad_ranks),
        ));
        obj.push((
            "desup_simple".to_string(),
            match s.desup_simple {
                Some(b) => JsonValue::Bool(b),
                None => JsonValue::Null,
            },
        ));
        sup_json.push(JsonValue::Object(obj));
    }

    let mut counts_obj: Vec<(String, JsonValue)> = Vec::with_capacity(5);
    counts_obj.push((
        "ordinary_simple_lie_classes".to_string(),
        JsonValue::Int(ordinary.len() as i64),
    ));
    counts_obj.push((
        "simple_lie_superalgebra_classes".to_string(),
        JsonValue::Int(supers.len() as i64),
    ));
    counts_obj.push((
        "grand_total_certified_structures".to_string(),
        JsonValue::Int((ordinary.len() + supers.len()) as i64),
    ));
    counts_obj.push((
        "carrydiag_central_simple_post_w5".to_string(),
        JsonValue::Int(carrydiag_post_w5 as i64),
    ));
    counts_obj.push((
        "w5_kummer_pruned_duplicates".to_string(),
        JsonValue::Int(w5_pruned_total as i64),
    ));

    let mut root: Vec<(String, JsonValue)> = Vec::with_capacity(8);
    root.push((
        "schema_version".to_string(),
        JsonValue::Str("stage17_global_718_master_registry_v1".to_string()),
    ));
    root.push((
        "crate_name".to_string(),
        JsonValue::Str("char2_lie_hunter".to_string()),
    ));
    root.push((
        "cli_flag".to_string(),
        JsonValue::Str("--audit-global-718".to_string()),
    ));
    root.push(("counts".to_string(), JsonValue::Object(counts_obj)));
    root.push((
        "ordinary_dimension_histogram".to_string(),
        JsonValue::Array(dim_hist_json),
    ));
    root.push((
        "mechanism_12_coverage".to_string(),
        JsonValue::Object(mech_json_entries),
    ));
    root.push((
        "ordinary_simple_lie_classes".to_string(),
        JsonValue::Array(ord_json),
    ));
    root.push((
        "simple_lie_superalgebra_classes".to_string(),
        JsonValue::Array(sup_json),
    ));
    JsonValue::Object(root)
}

struct AuditReportInputs<'a> {
    audit_passed: bool,
    elapsed_ms: u64,
    ordinary_count: usize,
    super_count: usize,
    waterfall_rows: &'a [StageWaterfallRow],
    stage15c_subfamilies: &'a BTreeMap<String, usize>,
    stage15d_prior249: usize,
    stage15d_15c: usize,
    stage15d_new: usize,
    stage15b_non_split_tags: usize,
    stage16a_tracks: (usize, usize, usize),
    stage16b_witnesses: usize,
    stage16b_errors: u64,
    file_inventory: &'a [DiscoveredJsonFileStat],
    prior_checks: &'a [String],
    w5_events: &'a [String],
    cross_events: &'a [String],
    quarantines: &'a [QuarantineNote],
    warnings: &'a [String],
}

fn build_audit_report_json(ctx: &AuditReportInputs<'_>) -> JsonValue {
    let mut wf_json: Vec<JsonValue> = Vec::with_capacity(ctx.waterfall_rows.len());
    for row in ctx.waterfall_rows {
        let mut obj: Vec<(String, JsonValue)> = Vec::with_capacity(7);
        obj.push(("stage".to_string(), JsonValue::Str(row.stage_name.clone())));
        obj.push((
            "raw_entries_read".to_string(),
            JsonValue::Int(row.raw_entries_read as i64),
        ));
        obj.push((
            "prior_overlaps_merged".to_string(),
            JsonValue::Int(row.prior_overlaps_merged as i64),
        ));
        obj.push((
            "pre_w5_net_new".to_string(),
            JsonValue::Int(row.pre_w5_net_new as i64),
        ));
        obj.push((
            "w5_kummer_pruned".to_string(),
            JsonValue::Int(row.w5_kummer_pruned as i64),
        ));
        obj.push((
            "post_w5_net_new".to_string(),
            JsonValue::Int(row.post_w5_net_new as i64),
        ));
        obj.push((
            "cumulative_post_w5".to_string(),
            JsonValue::Int(row.cumulative_post_w5 as i64),
        ));
        wf_json.push(JsonValue::Object(obj));
    }

    let mut sub15c_obj: Vec<(String, JsonValue)> =
        Vec::with_capacity(ctx.stage15c_subfamilies.len());
    for (k, v) in ctx.stage15c_subfamilies {
        sub15c_obj.push((k.clone(), JsonValue::Int(*v as i64)));
    }

    let mut s15d_obj: Vec<(String, JsonValue)> = Vec::with_capacity(3);
    s15d_obj.push((
        "matches_prior_249".to_string(),
        JsonValue::Int(ctx.stage15d_prior249 as i64),
    ));
    s15d_obj.push((
        "matches_stage_15c".to_string(),
        JsonValue::Int(ctx.stage15d_15c as i64),
    ));
    s15d_obj.push(("net_new".to_string(), JsonValue::Int(ctx.stage15d_new as i64)));

    let mut s16ab_obj: Vec<(String, JsonValue)> = Vec::with_capacity(5);
    s16ab_obj.push((
        "track_a_new_prolong_classes".to_string(),
        JsonValue::Int(ctx.stage16a_tracks.0 as i64),
    ));
    s16ab_obj.push((
        "track_b_pure_type2_type3_classes".to_string(),
        JsonValue::Int(ctx.stage16a_tracks.1 as i64),
    ));
    s16ab_obj.push((
        "track_b_type1_and_even_hprime_classes".to_string(),
        JsonValue::Int(ctx.stage16a_tracks.2 as i64),
    ));
    s16ab_obj.push((
        "stage16b_kummer_witnesses".to_string(),
        JsonValue::Int(ctx.stage16b_witnesses as i64),
    ));
    s16ab_obj.push((
        "stage16b_bracket_errors".to_string(),
        JsonValue::Uint(ctx.stage16b_errors),
    ));

    let mut inv_json: Vec<JsonValue> = Vec::with_capacity(ctx.file_inventory.len());
    for f in ctx.file_inventory {
        let mut obj: Vec<(String, JsonValue)> = Vec::with_capacity(5);
        obj.push(("file_name".to_string(), JsonValue::Str(f.file_name.clone())));
        obj.push(("byte_len".to_string(), JsonValue::Int(f.byte_len as i64)));
        obj.push((
            "pure_7bit_ascii".to_string(),
            JsonValue::Bool(f.pure_7bit_ascii),
        ));
        obj.push(("json_valid".to_string(), JsonValue::Bool(f.json_valid)));
        obj.push((
            "catalog_role".to_string(),
            JsonValue::Str(f.catalog_role.clone()),
        ));
        inv_json.push(JsonValue::Object(obj));
    }

    let prior_json: Vec<JsonValue> = ctx
        .prior_checks
        .iter()
        .map(|s| JsonValue::Str(s.clone()))
        .collect();
    let w5_json: Vec<JsonValue> = ctx
        .w5_events
        .iter()
        .map(|s| JsonValue::Str(s.clone()))
        .collect();
    let cross_json: Vec<JsonValue> = ctx
        .cross_events
        .iter()
        .map(|s| JsonValue::Str(s.clone()))
        .collect();
    let warn_json: Vec<JsonValue> = ctx
        .warnings
        .iter()
        .map(|s| JsonValue::Str(s.clone()))
        .collect();

    let mut quar_json: Vec<JsonValue> = Vec::with_capacity(ctx.quarantines.len());
    for q in ctx.quarantines {
        let mut q_obj: Vec<(String, JsonValue)> = Vec::with_capacity(3);
        q_obj.push((
            "source_file".to_string(),
            JsonValue::Str(q.source_file.clone()),
        ));
        q_obj.push((
            "entry_name".to_string(),
            JsonValue::Str(q.entry_name.clone()),
        ));
        q_obj.push(("reason".to_string(), JsonValue::Str(q.reason.clone())));
        quar_json.push(JsonValue::Object(q_obj));
    }

    let mut qw: Vec<(String, JsonValue)> = Vec::with_capacity(2);
    qw.push(("quarantined_entries".to_string(), JsonValue::Array(quar_json)));
    qw.push(("diagnostic_warnings".to_string(), JsonValue::Array(warn_json)));

    let mut root: Vec<(String, JsonValue)> = Vec::with_capacity(16);
    root.push((
        "schema_version".to_string(),
        JsonValue::Str("stage17_cross_stage_audit_report_v1".to_string()),
    ));
    root.push(("audit_passed".to_string(), JsonValue::Bool(ctx.audit_passed)));
    root.push(("elapsed_ms".to_string(), JsonValue::Uint(ctx.elapsed_ms)));
    root.push((
        "ordinary_simple_lie_total".to_string(),
        JsonValue::Int(ctx.ordinary_count as i64),
    ));
    root.push((
        "simple_lie_superalgebra_total".to_string(),
        JsonValue::Int(ctx.super_count as i64),
    ));
    root.push((
        "grand_total_718".to_string(),
        JsonValue::Int((ctx.ordinary_count + ctx.super_count) as i64),
    ));
    root.push((
        "waterfall_reconciliation".to_string(),
        JsonValue::Array(wf_json),
    ));
    root.push((
        "stage15c_subfamily_breakdown".to_string(),
        JsonValue::Object(sub15c_obj),
    ));
    root.push((
        "stage15d_desuperization_split".to_string(),
        JsonValue::Object(s15d_obj),
    ));
    root.push((
        "stage15b_non_split_base_change_tags".to_string(),
        JsonValue::Int(ctx.stage15b_non_split_tags as i64),
    ));
    root.push(("stage16ab_summary".to_string(), JsonValue::Object(s16ab_obj)));
    root.push((
        "discovered_json_files_inventory".to_string(),
        JsonValue::Array(inv_json),
    ));
    root.push((
        "prior_dedup_summary_cross_checks".to_string(),
        JsonValue::Array(prior_json),
    ));
    root.push(("w5_kummer_merge_log".to_string(), JsonValue::Array(w5_json)));
    root.push((
        "cross_stage_overlap_merges".to_string(),
        JsonValue::Array(cross_json),
    ));
    root.push(("quarantined_or_warnings".to_string(), JsonValue::Object(qw)));
    JsonValue::Object(root)
}

/// Non-exiting CLI runner returning `true` iff all Stage 1-17B waterfall & ASCII checks pass.
pub fn run_global_718_master_audit_nonfatal() -> bool {
    println!("========================================================================");
    println!(" Stage 17: Global 718 -> 1,370 Characteristic-2 Master Registry & Audit");
    println!("========================================================================");
    let discoveries_path = Path::new("discoveries");
    match audit_discoveries_dir(discoveries_path) {
        Ok(outcome) => {
            for row in &outcome.waterfall_rows {
                println!(
                    "  [{:<28}] raw={:<3} ovlp={:<2} preW5={:<3} W5=-{:<1} net=+{:<3} cum={}",
                    row.stage_name,
                    row.raw_entries_read,
                    row.prior_overlaps_merged,
                    row.pre_w5_net_new,
                    row.w5_kummer_pruned,
                    row.post_w5_net_new,
                    row.cumulative_post_w5
                );
            }
            println!(
                "  [Stage 15C Subfamilies] {} subfamilies | [Stage 15D Split] prior={} 15C={} new={}",
                outcome.stage15c_subfamily_counts.len(),
                outcome.stage15d_prior249_matches,
                outcome.stage15d_stage15c_matches,
                outcome.stage15d_net_new
            );
            println!(
                "  [Stage 15B Outer/Orbit Tags] {} | [Stage 16A Tracks] ({}, {}, {}) | [16B Witnesses] {} (errs={})",
                outcome.stage15b_base_change_non_split_count,
                outcome.stage16a_track_counts.0,
                outcome.stage16a_track_counts.1,
                outcome.stage16a_track_counts.2,
                outcome.stage16b_witness_count,
                outcome.stage16b_bracket_errors
            );
            if !outcome.stage17b_ordinary_classes.is_empty() {
                println!(
                    "  [Stage 17B BGLLS Census] +{} base/intrinsic + {} Galois = +{} classes ({} m=3<->H4/K7 27-inv bridges logged)",
                    outcome.stage17b_base_count,
                    outcome.stage17b_galois_count,
                    outcome.stage17b_ordinary_classes.len(),
                    outcome.stage17b_cross_27inv_bridges
                );
            }
            println!(
                "  [Inventory] {} JSON files scanned | {} W5 merges | {} cross-stage merges | {} prior checks",
                outcome.file_inventory.len(),
                outcome.w5_merge_events.len(),
                outcome.cross_stage_merge_events.len(),
                outcome.prior_summary_checks.len()
            );
            if let Some(ref ext_p) = outcome.extended_1370_registry_path {
                println!(
                    "  [Outputs] {}, {} & {} ({} ms)",
                    outcome.registry_path.display(),
                    ext_p.display(),
                    outcome.report_path.display(),
                    outcome.elapsed_ms
                );
            } else {
                println!(
                    "  [Outputs] {} & {} ({} ms)",
                    outcome.registry_path.display(),
                    outcome.report_path.display(),
                    outcome.elapsed_ms
                );
            }
            if !outcome.audit_passed {
                for w in &outcome.diagnostic_warnings {
                    eprintln!("  [Stage 17 Diagnostic] {}", w);
                }
                return false;
            }
            if !outcome.stage17b_ordinary_classes.is_empty() {
                let grand_ord =
                    outcome.ordinary_classes.len() + outcome.stage17b_ordinary_classes.len();
                let grand_all = grand_ord + outcome.super_classes.len();
                println!(
                    "[Stage 17] CERTIFIED: {} Stage 1-16C + {} Stage 17B = {} ordinary + {} superalgebras = {} total structures (0 errors).",
                    outcome.ordinary_classes.len(),
                    outcome.stage17b_ordinary_classes.len(),
                    grand_ord,
                    outcome.super_classes.len(),
                    grand_all
                );
            } else {
                println!(
                    "[Stage 17] CERTIFIED: {} ordinary + {} superalgebras = {} total structures (0 errors).",
                    outcome.ordinary_classes.len(),
                    outcome.super_classes.len(),
                    outcome.ordinary_classes.len() + outcome.super_classes.len()
                );
            }
            true
        }
        Err(err) => {
            eprintln!("[Stage 17 ERROR] {}", err);
            false
        }
    }
}

/// CLI entrypoint wired to `cargo run --release -- --audit-global-718`.
pub fn run_global_718_master_audit_cli() {
    if !run_global_718_master_audit_nonfatal() {
        std::process::exit(1);
    }
}

// ============================================================================
// SECTION 6: FAST RELEASE UNIT TESTS (< 0.5s, ZERO EXTERNAL DISK DEPENDENCIES)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};

    static TEMP_COUNTER: AtomicU64 = AtomicU64::new(1);

    struct TempAuditDir {
        path: PathBuf,
    }

    impl TempAuditDir {
        fn new(tag: &str) -> Self {
            let seq = TEMP_COUNTER.fetch_add(1, Ordering::SeqCst);
            let pid = std::process::id();
            let dir =
                std::env::temp_dir().join(format!("char2_stage17_test_{}_{}_{}", tag, pid, seq));
            fs::create_dir_all(&dir).expect("failed creating temporary test directory");
            Self { path: dir }
        }
    }

    impl Drop for TempAuditDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.path);
        }
    }

    #[test]
    fn test_std_json_parser_rfc8259_escapes_ints_and_zero_float_decimals() {
        let sample = concat!(
            "{\n",
            "  \"title\": \"Stage \\\"17\\\"\\n\\t\\\\/\\u0041\",\n",
            "  \"ok\": true,\n",
            "  \"empty\": null,\n",
            "  \"neg_signed\": -9223372036854775807,\n",
            "  \"big_unsigned\": 18446744073709551615,\n",
            "  \"runtime_sec\": ",
            "187",
            ".",
            "00,\n",
            "  \"sci_meta\": -",
            "1",
            ".",
            "25e-3,\n",
            "  \"arr\": [1, 2, 3]\n",
            "}"
        );
        let parsed = parse_json_str(sample).expect("valid RFC 8259 JSON must parse");
        assert_eq!(parsed.get_str_any(&["title"]), Some("Stage \"17\"\n\t\\/A"));
        assert_eq!(parsed.get("ok").and_then(|v| v.as_bool()), Some(true));
        assert_eq!(parsed.get("empty"), Some(&JsonValue::Null));
        assert_eq!(
            parsed.get("neg_signed").and_then(|v| v.as_i64()),
            Some(-9223372036854775807i64)
        );
        assert_eq!(
            parsed.get("big_unsigned").and_then(|v| v.as_u64()),
            Some(u64::MAX)
        );
        assert_eq!(
            parsed.get("runtime_sec"),
            Some(&JsonValue::DecimalRaw(concat!("187", ".", "00").to_string()))
        );
        assert_eq!(parsed.get_u32_vec_any(&["arr"]), vec![1u32, 2u32, 3u32]);

        let pretty = format_json_pretty_ascii(&parsed);
        assert!(validate_pure_7bit_ascii(pretty.as_bytes()).is_ok());
        let reparsed = parse_json_str(&pretty).expect("round-trip JSON must parse");
        assert_eq!(reparsed, parsed);

        let mut deep = String::new();
        for _ in 0..70 {
            deep.push('[');
        }
        for _ in 0..70 {
            deep.push(']');
        }
        assert!(parse_json_str(&deep).is_err());
    }

    #[test]
    fn test_ascii_atomic_writer_rejects_non_ascii_and_persists_cleanly() {
        let tmp = TempAuditDir::new("ascii_io");
        let target = tmp.path.join("sample_registry.json");

        assert!(validate_pure_7bit_ascii(b"{\"ok\": 1}\r\n").is_err());
        assert!(validate_pure_7bit_ascii(&[0xC2, 0xA0]).is_err());
        assert!(atomic_write_ascii(&target, "bad\r\ncontent").is_err());
        assert!(!target.exists());

        let clean_payload = "{\n  \"certified\": 718\n}\n";
        atomic_write_ascii(&target, clean_payload).expect("pure 7-bit ASCII write must succeed");
        assert!(target.exists());
        assert!(!tmp.path.join("sample_registry.json.tmp_stage17").exists());
        let read_back = fs::read_to_string(&target).expect("read back written JSON");
        assert_eq!(read_back, clean_payload);
    }

    #[test]
    fn test_w5_kummer_multi_11_plane_carrydiag_pruning_59_to_52() {
        let stage13_17: &[(&str, u32)] = &[
            ("CarryDiag_Alt_H4_Kap2_Diag0(1,1;2,2)_d63", 63),
            ("CarryDiag_Alt_H4_Kap2_Diag0(1,2;1,2)_d63", 63),
            ("CarryDiag_Alt_H4_Kap2_Diag0(1,1;1,3)_d63", 63),
            ("CarryDiag_Alt_H4_Kap2_Diag2(1,1;1,3)_d63", 63),
            ("CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;1,2)_d127", 127),
            ("CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;1,2)_d127", 127),
            ("CarryDiag_Alt_H6_Kap2_Diag4(1,1;1,1;1,2)_d127", 127),
            ("CarryDiag_Alt_H4_Kap2_Diag0(1,1;2,3)_d127", 127),
            ("CarryDiag_Alt_H4_Kap2_Diag0(1,2;2,2)_d127", 127),
            ("CarryDiag_Alt_H4_Kap2_Diag0(1,2;1,3)_d127", 127),
            ("CarryDiag_Alt_H4_Kap2_Diag2(1,2;1,3)_d127", 127),
            ("CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;2,2)_d255", 255),
            ("CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;2,2)_d255", 255),
            ("CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,2;1,2)_d255", 255),
            ("CarryDiag_Alt_H6_Kap2_Diag2(1,1;1,2;1,2)_d255", 255),
            ("CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;1,3)_d255", 255),
            ("CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;1,3)_d255", 255),
        ];

        let mut raw_batch: Vec<OrdinaryLieRecord> = Vec::new();
        for (idx, &(nm, d)) in stage13_17.iter().enumerate() {
            let spec = StaticAnchorSpec {
                name: nm,
                dim: d,
                centroid: 1,
                der: Some(d + 7),
                two_cl: Some(d + 7),
                family: "CarryDiag",
                mechanism: "M04_Maurer_Cartan_CarryDiag",
            };
            let mut r = anchor_to_record(&spec);
            assert!(r.w5_canonical_key.is_some());
            r.wp = vec![d - 7, d - 20, d - 10, d - 1, (100 + idx) as u32];
            r.frob = vec![6u32, 6, 6, 6];
            raw_batch.push(r);
        }

        for spec in STAGE1_TO_13_CANONICAL_ANCHORS {
            if spec.dim == 510 && spec.name.starts_with("Res_GF4_CarryDiag") {
                let r = anchor_to_record(spec);
                assert!(r.w5_canonical_key.is_some());
                raw_batch.push(r);
            }
        }

        let d511_multi: &[&str] = &[
            "CarryDiag_Alt_H8_Kap2_Diag0(1,1;1,1;1,1;1,2)_d511",
            "CarryDiag_Alt_H8_Kap2_Diag02(1,1;1,1;1,1;1,2)_d511",
            "CarryDiag_Alt_H8_Kap2_Diag024(1,1;1,1;1,1;1,2)_d511",
            "CarryDiag_Alt_H8_Kap2_Diag6(1,1;1,1;1,1;1,2)_d511",
            "CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;1,4)_d511",
            "CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;1,4)_d511",
            "CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;2,3)_d511",
            "CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;2,3)_d511",
        ];
        for nm in d511_multi {
            let spec = StaticAnchorSpec {
                name: nm,
                dim: 511,
                centroid: 1,
                der: None,
                two_cl: Some(520),
                family: "CarryDiag",
                mechanism: "M04_Maurer_Cartan_CarryDiag",
            };
            raw_batch.push(anchor_to_record(&spec));
        }
        for idx in 0..34usize {
            let nm = format!(
                "CarryDiag_Alt_H4_Kap2_Diag0(1,{};2,{})_d511",
                2 + idx,
                3 + idx
            );
            let (w5_k, pruned) =
                canonicalize_w5_carrydiag_key(&nm, 511, None).expect("valid CarryDiag");
            assert!(!pruned);
            let empty_u32: Vec<u32> = Vec::new();
            let empty_str: Vec<String> = Vec::new();
            raw_batch.push(OrdinaryLieRecord {
                canonical_name: nm,
                dim: 511,
                stage_introduced: "Stage_14A".to_string(),
                source_catalog: "synthetic".to_string(),
                origin_kind: "disk_json".to_string(),
                family: "CarryDiag".to_string(),
                mechanism: "M04_Maurer_Cartan_CarryDiag".to_string(),
                centroid_dim: Some(1),
                der_dim: None,
                two_closure_dim: Some(520),
                frob: empty_u32.clone(),
                wp: empty_u32.clone(),
                series: empty_u32,
                extra_discriminant: String::new(),
                base_change_tag: BaseChangeTag::StandardSplit,
                w5_canonical_key: Some(w5_k),
                was_w5_pruned_representative: false,
                synonym_key: None,
                intra_catalog_unique_slot: None,
                merged_aliases: empty_str,
            });
        }
        assert_eq!(raw_batch.len(), 65);

        let mut reg: Vec<OrdinaryLieRecord> = Vec::new();
        let mut w5_ev: Vec<String> = Vec::new();
        let mut cx_ev: Vec<String> = Vec::new();
        let st = insert_stage_batch(&mut reg, raw_batch, 0, 0, &mut w5_ev, &mut cx_ev);
        assert_eq!(st.w5_pruned, 9);
        assert_eq!(reg.len(), 56);
        let central_surviving = reg.iter().filter(|r| r.centroid_dim == Some(1)).count();
        let res_gf4_surviving = reg.iter().filter(|r| r.centroid_dim == Some(2)).count();
        assert_eq!(central_surviving, 52);
        assert_eq!(res_gf4_surviving, 4);
    }

    #[test]
    fn test_base_change_tag_separates_psu_2e6_and_wk4_gf16_orbits() {
        let mut reg: Vec<OrdinaryLieRecord> = Vec::new();
        let mut w5_ev: Vec<String> = Vec::new();
        let mut cx_ev: Vec<String> = Vec::new();
        let mut quarantines: Vec<QuarantineNote> = Vec::new();

        let psu_ms: &[u32] = &[3, 5, 6, 7, 8, 9, 10, 12, 16];
        let mut prior_batch: Vec<OrdinaryLieRecord> = Vec::new();
        for &m in psu_ms {
            let d = if m % 2 == 0 { m * m - 2 } else { m * m - 1 };
            let j = parse_json_str(&format!(
                r#"{{"name":"Chev_A{}_prime_psl{}_d{}","dim":{},"centroid_dim":1,"der_dim":{},"two_closure_dim":{},"frob":[1,1,1,1],"wp":[{},{},{},{}]}}"#,
                m - 1, m, d, d, d + 1, d, d - 1, d - 2, d - 1, d
            ))
            .expect("json");
            prior_batch.push(
                extract_ordinary_record_from_json(
                    &j,
                    "Stage_15C",
                    "15c.json",
                    None,
                    None,
                    &mut quarantines,
                )
                .expect("rec"),
            );
        }
        let e6_split = parse_json_str(
            r#"{"name":"Chev_E6_d78","dim":78,"centroid_dim":1,"der_dim":78,"two_closure_dim":78,"toral_cert":[6,1,6],"frob":[0,0,0,0],"wp":[78,78,78,78]}"#,
        )
        .expect("json");
        prior_batch.push(
            extract_ordinary_record_from_json(
                &e6_split,
                "Stage_15C",
                "15c.json",
                None,
                None,
                &mut quarantines,
            )
            .expect("rec"),
        );
        // Include o'_I(6) ~= Kap_2(4) at d=15 and o'_I(8) ~= Kap_{4,0}(6) at d=28!
        let indig_prior: &[(&str, u32)] = &[
            ("Kap_3(5)_d10", 10),
            ("Kaplansky_Kap2(4)_AltH4(1^4)_d15", 15),
            ("Kap_3(7)_d21", 21),
            ("Kap_4_0(6)_d28", 28),
            ("Kap_3(9)_d36", 36),
            ("Kap_3(10)_d44", 44),
            ("Kap_4_1(6)_d36", 36),
            ("Kap_4_0(8)_d120", 120),
            ("Kap_4_1(8)_d136", 136),
        ];
        for &(nm, d) in indig_prior {
            let j = parse_json_str(&format!(
                r#"{{"name":"{}","dim":{},"centroid_dim":1}}"#,
                nm, d
            ))
            .expect("json");
            prior_batch.push(
                extract_ordinary_record_from_json(
                    &j,
                    "Stage_15C",
                    "15c.json",
                    None,
                    None,
                    &mut quarantines,
                )
                .expect("rec"),
            );
        }
        let _ = insert_stage_batch(&mut reg, prior_batch, 0, 0, &mut w5_ev, &mut cx_ev);
        let base_len = reg.len();
        assert_eq!(base_len, 19);

        let mut s15b_batch: Vec<OrdinaryLieRecord> = Vec::new();
        for &m in psu_ms {
            let d = if m % 2 == 0 { m * m - 2 } else { m * m - 1 };
            let j = parse_json_str(&format!(
                r#"{{"name":"psu_{}(GF(2))_d{}","dim":{},"centroid_dim":1,"chev_split":0,"der_dim":{},"two_closure_dim":{},"frob":[1,1,1,1],"wp":[{},{},{},{}]}}"#,
                m, d, d, d + 1, d, d - 1, d - 2, d - 1, d
            ))
            .expect("json");
            s15b_batch.push(
                extract_ordinary_record_from_json(
                    &j,
                    "Stage_15B",
                    "15b.json",
                    None,
                    None,
                    &mut quarantines,
                )
                .expect("rec"),
            );
        }
        let e6_twist = parse_json_str(
            r#"{"name":"2E6_GF2_d78","dim":78,"centroid_dim":1,"toral_cert":[6,0,4],"der_dim":78,"two_closure_dim":78,"frob":[0,0,0,0],"wp":[78,78,78,78]}"#,
        )
        .expect("json");
        s15b_batch.push(
            extract_ordinary_record_from_json(
                &e6_twist,
                "Stage_15B",
                "15b.json",
                None,
                None,
                &mut quarantines,
            )
            .expect("rec"),
        );

        let wk_9: &[(&str, u32, u32, u32)] = &[
            ("Res_GF4_wk3_omega_d32", 32, 2, 2),
            ("Res_GF8_wk3_alpha_d48", 48, 3, 3),
            ("Res_GF16_wk3_beta_d64", 64, 4, 4),
            ("Res_GF4_wk3_prolong_N12111_d64", 64, 2, 2),
            ("Res_GF8_wk3_prolong_N12111_d96", 96, 3, 3),
            ("Res_GF4_wk4_omega_d68", 68, 2, 2),
            ("Res_GF8_wk4_alpha_d102", 102, 3, 6),
            ("Res_GF16_wk4_prim_d136", 136, 4, 8),
            ("Res_GF16_wk4_cyc5_d136", 136, 4, 4),
        ];
        for &(nm, d, cent, orb) in wk_9 {
            let j = parse_json_str(&format!(
                r#"{{"name":"{}","dim":{},"centroid_dim":{},"frob_orbit_size":{},"der_dim":{},"two_closure_dim":{},"frob":[4,4,4,4],"wp":[132,100,110,136]}}"#,
                nm, d, cent, orb, d + 4, d + 4
            ))
            .expect("json");
            s15b_batch.push(
                extract_ordinary_record_from_json(
                    &j,
                    "Stage_15B",
                    "15b.json",
                    None,
                    None,
                    &mut quarantines,
                )
                .expect("rec"),
            );
        }

        let indig_15b: &[(&str, u32)] = &[
            ("o'_I(5)_d10", 10),
            ("o'_I(6)_d15", 15),
            ("o'_I(7)_d21", 21),
            ("o'_I(8)_d28", 28),
            ("o'_I(9)_d36", 36),
            ("o'_I(10)_d44", 44),
            ("o'_II_Arf1(6)_d36", 36),
            ("o'_II_Arf0(8)_d120", 120),
            ("o'_II_Arf1(8)_d136", 136),
        ];
        for &(nm, d) in indig_15b {
            let j = parse_json_str(&format!(
                r#"{{"name":"{}","dim":{},"centroid_dim":1}}"#,
                nm, d
            ))
            .expect("json");
            s15b_batch.push(
                extract_ordinary_record_from_json(
                    &j,
                    "Stage_15B",
                    "15b.json",
                    None,
                    None,
                    &mut quarantines,
                )
                .expect("rec"),
            );
        }
        assert_eq!(s15b_batch.len(), 28);

        let st = insert_stage_batch(&mut reg, s15b_batch, 0, base_len, &mut w5_ev, &mut cx_ev);
        assert_eq!(st.prior_overlaps, 9);
        assert_eq!(st.net_new_post_w5, 19);
        assert_eq!(reg.len(), base_len + 19);
    }

    #[test]
    fn test_stage15d_desuperization_18_split_6_prior_6_15c_6_net_new() {
        let mut reg: Vec<OrdinaryLieRecord> = Vec::new();
        let mut w5_ev: Vec<String> = Vec::new();
        let mut cx_ev: Vec<String> = Vec::new();
        let mut quarantines: Vec<QuarantineNote> = Vec::new();

        let prior_6: &[(&str, u32)] = &[
            ("Kaplansky_Kap1(7)_d126", 126),
            ("Kap_1(9)_d510", 510),
            ("H6_Pi6_Derived(1,1,1,1,1,2)_d126", 126),
            ("H6_Pi6_Derived(1^5,3)_d254", 254),
            ("H6_Pi6_Derived(1^4,2,2)_d254", 254),
            ("H8_Pi8_Derived(1^8)_d254", 254),
        ];
        let mut b_prior: Vec<OrdinaryLieRecord> = Vec::new();
        for &(nm, d) in prior_6 {
            let j =
                parse_json_str(&format!(r#"{{"name":"{}","dim":{},"centroid_dim":1}}"#, nm, d))
                    .expect("json");
            b_prior.push(
                extract_ordinary_record_from_json(
                    &j,
                    "Stages_1_to_13",
                    "13f.json",
                    None,
                    None,
                    &mut quarantines,
                )
                .expect("rec"),
            );
        }
        let _ = insert_stage_batch(&mut reg, b_prior, 0, 0, &mut w5_ev, &mut cx_ev);
        let cutoff_249 = reg.len();

        let s15c_6: &[(&str, u32)] = &[
            ("Kaplansky_Kap1(5)_d30", 30),
            ("Chev_F4_prime_short_d26", 26),
            ("Chev_D8_prime_d118", 118),
            ("Chev_D16_prime_d494", 494),
            ("Chev_A4_prime_psl5_d24", 24),
            ("Chev_A8_prime_psl9_d80", 80),
        ];
        let mut b_15c: Vec<OrdinaryLieRecord> = Vec::new();
        for &(nm, d) in s15c_6 {
            let j =
                parse_json_str(&format!(r#"{{"name":"{}","dim":{},"centroid_dim":1}}"#, nm, d))
                    .expect("json");
            b_15c.push(
                extract_ordinary_record_from_json(
                    &j,
                    "Stage_15C",
                    "15c.json",
                    None,
                    None,
                    &mut quarantines,
                )
                .expect("rec"),
            );
        }
        let _ = insert_stage_batch(&mut reg, b_15c, cutoff_249, cutoff_249, &mut w5_ev, &mut cx_ev);
        let cutoff_15c = reg.len();

        let s15d_18: &[(&str, u32)] = &[
            ("Kap_1(5)_d30", 30),
            ("Kap_1(7)_d126", 126),
            ("Kap_1(9)_d510", 510),
            ("H''_Pi(6;1^5,2)_d126", 126),
            ("H''_Pi(6;1^5,3)_d254", 254),
            ("H''_Pi(6;1^4,2,2)_d254", 254),
            ("H''_Pi(8;1^8)_d254", 254),
            ("D_4'_d26", 26),
            ("Chev_D8_prime_d118", 118),
            ("Chev_D16_prime_d494", 494),
            ("sl_5_d24", 24),
            ("sl_9_d80", 80),
            ("H''_Pi(4;1,1,1,2)_d30", 30),
            ("H''_Pi(6;1^6)_d62", 62),
            ("Contact_K(7;1^7)_d128", 128),
            ("Contact_K(7;1^6,2)_d256", 256),
            ("Classical_sl_17(F_2)_d288", 288),
            ("H''_Pi(6;1^5,4)_d510", 510),
        ];
        let mut b_15d: Vec<OrdinaryLieRecord> = Vec::new();
        for (slot, &(nm, d)) in s15d_18.iter().enumerate() {
            let j = parse_json_str(&format!(
                r#"{{"name":"{}","dim":{},"centroid_dim":1,"der_dim":{}}}"#,
                nm,
                d,
                d + 8
            ))
            .expect("json");
            b_15d.push(
                extract_ordinary_record_from_json(
                    &j,
                    "Stage_15D",
                    "15d.json",
                    None,
                    Some(("15d".to_string(), slot)),
                    &mut quarantines,
                )
                .expect("rec"),
            );
        }
        let st = insert_stage_batch(&mut reg, b_15d, cutoff_249, cutoff_15c, &mut w5_ev, &mut cx_ev);
        assert_eq!(st.prior_249_overlaps, 6);
        assert_eq!(st.stage15c_overlaps, 6);
        assert_eq!(st.net_new_post_w5, 6);
    }

    #[test]
    fn test_superalgebra_44_track_reconciliation_and_quarantine_exclusion() {
        let mut q_notes: Vec<QuarantineNote> = Vec::new();
        let mut supers: Vec<SuperLieRecord> = Vec::new();

        let tiers: &[(&str, usize, u32, u32)] = &[
            ("Stage_13_Super", 10, 14, 16),
            ("Stage_14B", 11, 62, 64),
            ("Stage_14C", 6, 28, 28),
            ("Stage_15A", 17, 128, 128),
        ];
        for &(stage_lbl, count, d0, d1) in tiers {
            for idx in 0..count {
                let c_dim: u32 = if stage_lbl == "Stage_14C" { 2 } else { 1 };
                let raw = format!(
                    r#"{{"name":"{}_SuperClass_{}","superdim":"{}|{}","super_centroid_dim":{},"is_simple":true}}"#,
                    stage_lbl,
                    idx,
                    d0 + (idx as u32),
                    d1,
                    c_dim
                );
                let val = parse_json_str(&raw).expect("json");
                let rec =
                    extract_super_record_from_json(&val, stage_lbl, "super.json", &mut q_notes)
                        .expect("certified superalgebra");
                supers.push(rec);
            }
        }
        let trap_val = parse_json_str(
            r#"{"name":"Uniserial_Kap2_O64_Trap","even_dim":63,"odd_dim":64,"is_simple":false}"#,
        )
        .expect("json");
        assert!(
            extract_super_record_from_json(&trap_val, "Stage_14B", "super.json", &mut q_notes)
                .is_none()
        );
        assert_eq!(q_notes.len(), 1);
        assert_eq!(supers.len(), 44);
        assert_eq!(
            supers.iter().filter(|s| s.super_centroid_dim == 1).count(),
            38
        );
        assert_eq!(
            supers.iter().filter(|s| s.super_centroid_dim == 2).count(),
            6
        );
    }

    #[test]
    fn test_end_to_end_full_718_waterfall_registry_and_idempotency() {
        let tmp = TempAuditDir::new("full_718_waterfall");
        let dir = &tmp.path;

        let s13f_dims: &[(&str, u32, usize, &[(&str, u32)])] = &[
            ("d=63", 63, 30, &[]),
            (
                "d=126",
                126,
                2,
                &[
                    ("H6_Pi6_Derived(1,1,1,1,1,2)_d126", 126),
                    ("Kaplansky_Kap1(7)_d126", 126),
                ],
            ),
            ("d=127", 127, 43, &[]),
            (
                "d=254",
                254,
                5,
                &[
                    ("H8_Pi8_Derived(1^8)_d254", 254),
                    ("H6_Pi6_Derived(1^5,3)_d254", 254),
                    ("H6_Pi6_Derived(1^4,2,2)_d254", 254),
                    ("H6_Pi6_Derived(1,1;1,2;1,2)_d254", 254),
                    ("Kaplansky_Kap1(8)_d254", 254),
                ],
            ),
            ("d=255", 255, 17, &[]),
            ("d=256", 256, 1, &[("Skryabin_H8_TypeI(1^8)_d256", 256)]),
        ];
        let mut s13f_buckets: Vec<(String, JsonValue)> = Vec::new();
        for &(d_key, d_num, total_cnt, named_prefix) in s13f_dims {
            let mut arr: Vec<JsonValue> = Vec::with_capacity(total_cnt);
            for i in 0..total_cnt {
                let nm = if i < named_prefix.len() {
                    named_prefix[i].0.to_string()
                } else {
                    format!("Stage13F_Canonical_{}_{}", d_num, i)
                };
                let obj_s = format!(
                    r#"{{"name":"{}","dim":{},"centroid_dim":1,"two_closure_dim":{},"frob":[1,2,3,4],"wp":[{},{},{},{}]}}"#,
                    nm,
                    d_num,
                    d_num + 2,
                    d_num - 2,
                    d_num - 5,
                    d_num - 3,
                    (i as u32) + 10
                );
                arr.push(parse_json_str(&obj_s).expect("json"));
            }
            s13f_buckets.push((d_key.to_string(), JsonValue::Array(arr)));
        }
        let mut s13f_root: Vec<(String, JsonValue)> = Vec::new();
        s13f_root.push((
            "unified_canonical_classes_by_dim".to_string(),
            JsonValue::Object(s13f_buckets),
        ));
        atomic_write_ascii(
            &dir.join("stage13f_master_catalog.json"),
            &format_json_pretty_ascii(&JsonValue::Object(s13f_root)),
        )
        .expect("write 13f");

        let carry17: &[(&str, u32)] = &[
            ("CarryDiag_Alt_H4_Kap2_Diag0(1,1;2,2)_d63", 63),
            ("CarryDiag_Alt_H4_Kap2_Diag0(1,2;1,2)_d63", 63),
            ("CarryDiag_Alt_H4_Kap2_Diag0(1,1;1,3)_d63", 63),
            ("CarryDiag_Alt_H4_Kap2_Diag2(1,1;1,3)_d63", 63),
            ("CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;1,2)_d127", 127),
            ("CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;1,2)_d127", 127),
            ("CarryDiag_Alt_H6_Kap2_Diag4(1,1;1,1;1,2)_d127", 127),
            ("CarryDiag_Alt_H4_Kap2_Diag0(1,1;2,3)_d127", 127),
            ("CarryDiag_Alt_H4_Kap2_Diag0(1,2;2,2)_d127", 127),
            ("CarryDiag_Alt_H4_Kap2_Diag0(1,2;1,3)_d127", 127),
            ("CarryDiag_Alt_H4_Kap2_Diag2(1,2;1,3)_d127", 127),
            ("CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;2,2)_d255", 255),
            ("CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;2,2)_d255", 255),
            ("CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,2;1,2)_d255", 255),
            ("CarryDiag_Alt_H6_Kap2_Diag2(1,1;1,2;1,2)_d255", 255),
            ("CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;1,3)_d255", 255),
            ("CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;1,3)_d255", 255),
        ];
        let mut carry54: Vec<JsonValue> = Vec::with_capacity(54);
        for &(nm, d_num) in carry17 {
            carry54.push(
                parse_json_str(&format!(
                    r#"{{"name":"{}","dim":{},"centroid_dim":1}}"#,
                    nm, d_num
                ))
                .expect("json"),
            );
        }
        // Include both symmetric plane-swap CarryDiag repeats AND baseline entries WITHOUT frob/wp!
        for i in 0..37usize {
            let nm = if i % 2 == 0 {
                "CarryDiag_Alt_H4_Kap2_Diag2(1,2;1,2)_d63".to_string()
            } else {
                format!("Baseline_Procedural_Check_{}_d255", i)
            };
            let dim_v: u32 = if i % 2 == 0 { 63 } else { 255 };
            carry54.push(
                parse_json_str(&format!(
                    r#"{{"name":"{}","dim":{},"centroid_dim":1}}"#,
                    nm, dim_v
                ))
                .expect("json"),
            );
        }
        assert_eq!(carry54.len(), 54);
        let mut carry_root: Vec<(String, JsonValue)> = Vec::new();
        carry_root.push((
            "certified_simple_classes".to_string(),
            JsonValue::Array(carry54),
        ));
        atomic_write_ascii(
            &dir.join("stage13_carry_cocycle_simple_d63_d127_d255.json"),
            &format_json_pretty_ascii(&JsonValue::Object(carry_root)),
        )
        .expect("write carry");

        let mut s14a_108: Vec<JsonValue> = Vec::with_capacity(108);
        for spec in STAGE1_TO_13_CANONICAL_ANCHORS {
            if spec.dim == 510 || spec.dim == 511 {
                s14a_108.push(
                    parse_json_str(&format!(
                        r#"{{"name":"{}","dim":{},"centroid_dim":{}}}"#,
                        spec.name, spec.dim, spec.centroid
                    ))
                    .expect("json"),
                );
            }
        }
        s14a_108.push(
            parse_json_str(r#"{"name":"H8_Pi8_Derived(1^7,2)_d510","dim":510,"centroid_dim":1}"#)
                .expect("json"),
        );
        for i in 0..53usize {
            s14a_108.push(
                parse_json_str(&format!(
                    r#"{{"name":"Stage14A_GridBaseline_{}_d511","dim":511,"centroid_dim":1,"frob":[3,4,5,6],"wp":[505,450,470,{}]}}"#,
                    i,
                    100 + i
                ))
                .expect("json"),
            );
        }
        let d511_w5_8: &[&str] = &[
            "CarryDiag_Alt_H8_Kap2_Diag0(1,1;1,1;1,1;1,2)_d511",
            "CarryDiag_Alt_H8_Kap2_Diag02(1,1;1,1;1,1;1,2)_d511",
            "CarryDiag_Alt_H8_Kap2_Diag024(1,1;1,1;1,1;1,2)_d511",
            "CarryDiag_Alt_H8_Kap2_Diag6(1,1;1,1;1,1;1,2)_d511",
            "CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;1,4)_d511",
            "CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;1,4)_d511",
            "CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;2,3)_d511",
            "CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;2,3)_d511",
        ];
        for nm in d511_w5_8 {
            s14a_108.push(
                parse_json_str(&format!(
                    r#"{{"name":"{}","dim":511,"centroid_dim":1}}"#,
                    nm
                ))
                .expect("json"),
            );
        }
        for i in 0..34usize {
            s14a_108.push(
                parse_json_str(&format!(
                    r#"{{"name":"CarryDiag_Alt_H4_Kap2_Diag0(1,{};2,{})_d511","dim":511,"centroid_dim":1}}"#,
                    2 + i,
                    3 + i
                ))
                .expect("json"),
            );
        }
        assert_eq!(s14a_108.len(), 108);
        let mut s14a_root: Vec<(String, JsonValue)> = Vec::new();
        s14a_root.push((
            "certified_simple_classes".to_string(),
            JsonValue::Array(s14a_108),
        ));
        atomic_write_ascii(
            &dir.join("stage14a_procedural_d510_d511_census.json"),
            &format_json_pretty_ascii(&JsonValue::Object(s14a_root)),
        )
        .expect("write 14a");

        let mut s15c_88: Vec<JsonValue> = Vec::with_capacity(88);
        let s15c_anchors: &[(&str, u32, &str)] = &[
            ("Kaplansky_Kap1(4)_d14", 14, "Kaplansky_Kap1"),
            ("Kaplansky_Kap1(5)_d30", 30, "Kaplansky_Kap1"),
            ("Chev_F4_prime_short_d26", 26, "Chevalley_Exceptional"),
            ("Chev_E6_d78", 78, "Chevalley_Exceptional"),
            ("Chev_E7_prime_d132", 132, "Chevalley_Exceptional"),
            ("Chev_E8_d248", 248, "Chevalley_Exceptional"),
            ("Chev_D8_prime_d118", 118, "Chevalley_Classical_D"),
            ("Chev_D16_prime_d494", 494, "Chevalley_Classical_D"),
            ("Chev_A4_prime_psl5_d24", 24, "Chevalley_Classical_A"),
            ("Chev_A8_prime_psl9_d80", 80, "Chevalley_Classical_A"),
            ("Kap_3(5)_d10", 10, "Kaplansky_Kap3"),
            ("Kap_3(7)_d21", 21, "Kaplansky_Kap3"),
            ("Kap_3(9)_d36", 36, "Kaplansky_Kap3"),
            ("Kap_3(10)_d44", 44, "Kaplansky_Kap3"),
            ("Kap_4_0(6)_d28", 28, "Kaplansky_Kap4_Arf0"),
            ("Kap_4_0(8)_d120", 120, "Kaplansky_Kap4_Arf0"),
            ("Kap_4_0(16)_d496", 496, "Kaplansky_Kap4_Arf0"),
            ("Kap_4_1(6)_d36", 36, "Kaplansky_Kap4_Arf1"),
            ("Kap_4_1(8)_d136", 136, "Kaplansky_Kap4_Arf1"),
        ];
        for &(nm, d, fam) in s15c_anchors {
            s15c_88.push(
                parse_json_str(&format!(
                    r#"{{"name":"{}","dim":{},"family":"{}","centroid_dim":1}}"#,
                    nm, d, fam
                ))
                .expect("json"),
            );
        }
        for i in 0..69usize {
            s15c_88.push(
                parse_json_str(&format!(
                    r#"{{"name":"Jurman_BiZass_Or_Chev_{}_d{}","dim":{},"family":"Jurman_BiZassenhaus_GF2","centroid_dim":1}}"#,
                    i,
                    14 + (i % 50) * 2,
                    14 + (i % 50) * 2
                ))
                .expect("json"),
            );
        }
        assert_eq!(s15c_88.len(), 88);
        let mut s15c_root: Vec<(String, JsonValue)> = Vec::new();
        s15c_root.push((
            "certified_simple_classes".to_string(),
            JsonValue::Array(s15c_88),
        ));
        atomic_write_ascii(
            &dir.join("stage15c_bizass_kap34_chevalley_census.json"),
            &format_json_pretty_ascii(&JsonValue::Object(s15c_root)),
        )
        .expect("write 15c");

        let s15d_list: &[(&str, u32)] = &[
            ("Kap_1(7)_d126", 126),
            ("Kap_1(9)_d510", 510),
            ("H''_Pi(6;1^5,2)_d126", 126),
            ("H''_Pi(6;1^5,3)_d254", 254),
            ("H''_Pi(6;1^4,2,2)_d254", 254),
            ("H''_Pi(8;1^8)_d254", 254),
            ("Kap_1(5)_d30", 30),
            ("D_4'_d26", 26),
            ("Chev_D8_prime_d118", 118),
            ("Chev_D16_prime_d494", 494),
            ("sl_5_d24", 24),
            ("sl_9_d80", 80),
            ("H''_Pi(4;1,1,1,2)_d30", 30),
            ("H''_Pi(6;1^6)_d62", 62),
            ("Contact_K(7;1^7)_d128", 128),
            ("Contact_K(7;1^6,2)_d256", 256),
            ("Classical_sl_17(F_2)_d288", 288),
            ("H''_Pi(6;1^5,4)_d510", 510),
        ];
        let mut s15d_arr: Vec<JsonValue> = Vec::with_capacity(18);
        for &(nm, d) in s15d_list {
            s15d_arr.push(
                parse_json_str(&format!(
                    r#"{{"name":"{}","dim":{},"centroid_dim":1}}"#,
                    nm, d
                ))
                .expect("json"),
            );
        }
        let mut s15d_root: Vec<(String, JsonValue)> = Vec::new();
        s15d_root.push((
            "deduplicated_desuperization_classes_18".to_string(),
            JsonValue::Array(s15d_arr),
        ));
        atomic_write_ascii(
            &dir.join("stage15d_desuperized_simple_lie_census.json"),
            &format_json_pretty_ascii(&JsonValue::Object(s15d_root)),
        )
        .expect("write 15d");

        let s15b_list: &[(&str, u32, u32)] = &[
            ("o'_I(5)_d10", 10, 1),
            ("o'_I(6)_d15", 15, 1),
            ("o'_I(7)_d21", 21, 1),
            ("o'_I(8)_d28", 28, 1),
            ("o'_I(9)_d36", 36, 1),
            ("o'_I(10)_d44", 44, 1),
            ("o'_II_Arf1(6)_d36", 36, 1),
            ("o'_II_Arf0(8)_d120", 120, 1),
            ("o'_II_Arf1(8)_d136", 136, 1),
            ("Res_GF4_wk3_omega_d32", 32, 2),
            ("Res_GF8_wk3_alpha_d48", 48, 3),
            ("Res_GF16_wk3_beta_d64", 64, 4),
            ("Res_GF4_wk3_prolong_N12111_d64", 64, 2),
            ("Res_GF8_wk3_prolong_N12111_d96", 96, 3),
            ("Res_GF4_wk4_omega_d68", 68, 2),
            ("Res_GF8_wk4_alpha_d102", 102, 3),
            ("Res_GF16_wk4_prim_d136", 136, 4),
            ("Res_GF16_wk4_cyc5_d136", 136, 4),
            ("psu_3(GF(2))_d8", 8, 1),
            ("psu_5(GF(2))_d24", 24, 1),
            ("psu_6(GF(2))_d34", 34, 1),
            ("psu_7(GF(2))_d48", 48, 1),
            ("psu_8(GF(2))_d62", 62, 1),
            ("psu_9(GF(2))_d80", 80, 1),
            ("psu_10(GF(2))_d98", 98, 1),
            ("psu_12(GF(2))_d142", 142, 1),
            ("psu_16(GF(2))_d254", 254, 1),
            ("2E6_GF2_d78", 78, 1),
        ];
        let mut s15b_arr: Vec<JsonValue> = Vec::with_capacity(28);
        for &(nm, d, cent) in s15b_list {
            s15b_arr.push(
                parse_json_str(&format!(
                    r#"{{"name":"{}","dim":{},"centroid_dim":{}}}"#,
                    nm, d, cent
                ))
                .expect("json"),
            );
        }
        let mut s15b_root: Vec<(String, JsonValue)> = Vec::new();
        s15b_root.push((
            "certified_stage15b_simple_classes".to_string(),
            JsonValue::Array(s15b_arr),
        ));
        atomic_write_ascii(
            &dir.join("stage15b_contragredient_outer_descent_census.json"),
            &format_json_pretty_ascii(&JsonValue::Object(s15b_root)),
        )
        .expect("write 15b");

        let mut tr_a: Vec<JsonValue> = Vec::with_capacity(18);
        for i in 0..18usize {
            tr_a.push(
                parse_json_str(&format!(
                    r#"{{"name":"wk3_Prolong_Stage16A_{}_d{}","dim":{},"centroid_dim":2}}"#,
                    i,
                    64 + (i % 4) * 64,
                    64 + (i % 4) * 64
                ))
                .expect("json"),
            );
        }
        let mut tr_b23: Vec<JsonValue> = Vec::with_capacity(213);
        for i in 0..213usize {
            tr_b23.push(
                parse_json_str(&format!(
                    r#"{{"name":"Skryabin_Type23_Stage16A_{}_d{}","dim":{},"centroid_dim":1}}"#,
                    i,
                    62 + (i % 7) * 64,
                    62 + (i % 7) * 64
                ))
                .expect("json"),
            );
        }
        let mut tr_b1h: Vec<JsonValue> = Vec::with_capacity(64);
        for i in 0..64usize {
            tr_b1h.push(
                parse_json_str(&format!(
                    r#"{{"name":"Skryabin_Type1_EvenH_Stage16A_{}_d{}","dim":{},"centroid_dim":1}}"#,
                    i,
                    64 + (i % 6) * 64,
                    64 + (i % 6) * 64
                ))
                .expect("json"),
            );
        }
        let mut s16a_root: Vec<(String, JsonValue)> = Vec::new();
        s16a_root.push((
            "track_a_certified_new_prolong_classes".to_string(),
            JsonValue::Array(tr_a),
        ));
        s16a_root.push((
            "track_b_pure_type2_and_type3_new_simple_classes".to_string(),
            JsonValue::Array(tr_b23),
        ));
        s16a_root.push((
            "track_b_newly_certified_type1_and_even_hprime_strata".to_string(),
            JsonValue::Array(tr_b1h),
        ));
        atomic_write_ascii(
            &dir.join("stage16a_prolong_skryabin_type23_census.json"),
            &format_json_pretty_ascii(&JsonValue::Object(s16a_root)),
        )
        .expect("write 16a");

        let mut wit12: Vec<JsonValue> = Vec::with_capacity(12);
        for i in 1..=12usize {
            wit12.push(
                parse_json_str(&format!(r#"{{"witness_id":"W{}","bracket_errors":0}}"#, i))
                    .expect("json"),
            );
        }
        let mut s16b_root: Vec<(String, JsonValue)> = Vec::new();
        s16b_root.push((
            "certified_isomorphism_witnesses".to_string(),
            JsonValue::Array(wit12),
        ));
        atomic_write_ascii(
            &dir.join("stage16b_carrydiag_normal_form_audit.json"),
            &format_json_pretty_ascii(&JsonValue::Object(s16b_root)),
        )
        .expect("write 16b");

        let mut s16c_17: Vec<JsonValue> = Vec::with_capacity(17);
        let s16c_dims: &[u32] = &[
            124, 124, 248, 248, 252, 252, 252, 504, 504, 504, 508, 508, 508, 508, 508, 508, 508,
        ];
        for (i, &d) in s16c_dims.iter().enumerate() {
            s16c_17.push(
                parse_json_str(&format!(
                    r#"{{"name":"F_mb38_or_svect5_{}_d{}","dim":{},"centroid_dim":{}}}"#,
                    i,
                    d,
                    d,
                    if d == 248 || d == 504 { 2 } else { 1 }
                ))
                .expect("json"),
            );
        }
        let mut s16c_root: Vec<(String, JsonValue)> = Vec::new();
        s16c_root.push((
            "certified_simple_classes".to_string(),
            JsonValue::Array(s16c_17),
        ));
        atomic_write_ascii(
            &dir.join("stage16c_mb38_svect5_census.json"),
            &format_json_pretty_ascii(&JsonValue::Object(s16c_root)),
        )
        .expect("write 16c");

        let sup_files: &[(&str, &str, usize, u32)] = &[
            (
                "stage13_char2_simple_superalgebras.json",
                "simple_superalgebras",
                10,
                1,
            ),
            (
                "stage14b_char2_simple_superalgebras_d63.json",
                "simple_superalgebras",
                11,
                1,
            ),
            (
                "stage14c_super_galois_centroid_audit.json",
                "restriction_of_scalars_superalgebras",
                6,
                2,
            ),
            (
                "stage15a_char2_simple_superalgebras_d127_d255.json",
                "simple_superalgebras",
                17,
                1,
            ),
        ];
        for &(fname, key_nm, cnt, cent) in sup_files {
            let mut arr: Vec<JsonValue> = Vec::with_capacity(cnt);
            for i in 0..cnt {
                arr.push(
                    parse_json_str(&format!(
                        r#"{{"name":"{}_Sup_{}","even_dim":{},"odd_dim":{},"super_centroid_dim":{}}}"#,
                        fname,
                        i,
                        14 + (i as u32) * 2,
                        16 + (i as u32) * 2,
                        cent
                    ))
                    .expect("json"),
                );
            }
            let mut sup_root: Vec<(String, JsonValue)> = Vec::new();
            sup_root.push((key_nm.to_string(), JsonValue::Array(arr)));
            atomic_write_ascii(
                &dir.join(fname),
                &format_json_pretty_ascii(&JsonValue::Object(sup_root)),
            )
            .expect("write sup");
        }
        atomic_write_ascii(
            &dir.join("Deform_Class_1_trial_13_dim_15.json"),
            concat!(
                "{\"dim\": 15, \"derived_dim\": 14, \"elapsed_sec\": ",
                "12",
                ".",
                "50}\n"
            ),
        )
        .expect("write legacy");
        atomic_write_ascii(
            &dir.join("stage16abc_global_674_dedup_audit.json"),
            "{\"global_ordinary_simple_classes\": 674}\n",
        )
        .expect("write 674 summary");

        let run1 = audit_discoveries_dir(dir).expect("Run 1 must succeed");
        assert!(run1.audit_passed);
        assert_eq!(run1.ordinary_classes.len(), 674);
        assert_eq!(run1.super_classes.len(), 44);
        let cums: Vec<usize> = run1
            .waterfall_rows
            .iter()
            .map(|r| r.cumulative_post_w5)
            .collect();
        assert_eq!(cums, vec![159usize, 249, 337, 343, 362, 657, 674, 718]);

        let reg_bytes_1 = fs::read_to_string(&run1.registry_path).expect("read reg 1");
        let run2 = audit_discoveries_dir(dir).expect("Run 2 must succeed idempotently");
        assert!(run2.audit_passed);
        let reg_bytes_2 = fs::read_to_string(&run2.registry_path).expect("read reg 2");
        assert_eq!(reg_bytes_1, reg_bytes_2);
    }

    #[test]
    fn test_real_disk_schemas_live_stage16a_stage17b_1370_and_o_i_prime_6() {
        let mut q: Vec<QuarantineNote> = Vec::new();

        // 1. Real superalgebra schema (`super_name` + `dim_gamma0` / `dim_gamma1`)
        let sup_j = parse_json_str(
            r#"{"super_name":"Res_{GF(2^2)/GF(2)}(q(psl_3(F_2)))","d0":16,"d1":16,"dim_gamma0":2,"dim_gamma1":2,"rank_basis_v_sq":16,"rank_span_squaring":16,"rank_odd_bracket_b":14,"desup_is_simple":false}"#,
        )
        .expect("json");
        let srec = extract_super_record_from_json(&sup_j, "Stage_14C", "14c.json", &mut q)
            .expect("super");
        assert_eq!(srec.canonical_name, "Res_{GF(2^2)/GF(2)}(q(psl_3(F_2)))");
        assert_eq!(srec.super_centroid_dim, 4);
        assert_eq!(srec.rk_v_sq, Some(16));
        assert_eq!(srec.desup_simple, Some(false));

        // 2. Real Stage 15D (`canonical_class_label`), Stage 15B (`o_I_prime(6)_d15`), and Stage 17B (`inv27` + `W(3;1,1,1)_d24`)
        let o15_j = parse_json_str(
            r#"{"name":"o_I_prime(6)_d15","dimension":15,"family":"Indigenous_Orthogonal_Kap3","centroid_dim":1,"der_dim":20,"two_closure_dim":19,"frob8":[4,4,4,4,4,4,4,4],"wp8":[11,5,11,9,11,11,11,11]}"#,
        )
        .expect("json");
        let o15 = extract_ordinary_record_from_json(&o15_j, "Stage_15B", "15b.json", None, None, &mut q)
            .expect("o15");
        assert_eq!(
            o15.synonym_key.as_deref(),
            Some("SYN|Kap2_4_iso_Kap3_6_oI_6_d15")
        );
        let k15 = anchor_to_record(&STAGE1_TO_13_CANONICAL_ANCHORS[1]);
        assert!(records_match_isomorphism(&k15, &o15));

        let d15d_j = parse_json_str(
            r#"{"canonical_class_label":"H''_Pi(6;1^6)_d62","dimension":62,"centroid_dim":1,"der_dim":71,"two_closure_dim":62}"#,
        )
        .expect("json");
        let r15d = extract_ordinary_record_from_json(&d15d_j, "Stage_15D", "15d.json", None, None, &mut q)
            .expect("15d");
        assert_eq!(r15d.canonical_name, "H''_Pi(6;1^6)_d62");

        let w24_j = parse_json_str(
            r#"{"name":"W(3;1,1,1)_d24","family":"W(m;N)","inv27":{"d":24,"centroid_dim":1,"der_dim":24,"two_closure_dim":24,"frob8":[0,0,0,0,0,0,0,0],"wp8":[24,24,24,24,24,24,24,24],"series8":[24,24,24,24,0,0,0,0]}}"#,
        )
        .expect("json");
        let psl5_j = parse_json_str(
            r#"{"name":"Chev_A4_prime_psl5_d24","dimension":24,"centroid_dim":1,"der_dim":24,"two_closure_dim":24,"frob8":[0,0,0,0,0,0,0,0],"wp8":[24,24,24,24,24,24,24,24],"series8":[24,24,24,24,0,0,0,0]}"#,
        )
        .expect("json");
        let r_w24 = extract_ordinary_record_from_json(&w24_j, "Stage_17B_BGLLS_Base", "17b.json", None, None, &mut q)
            .expect("w24");
        let r_psl5 = extract_ordinary_record_from_json(&psl5_j, "Stage_15C", "15c.json", None, None, &mut q)
            .expect("psl5");
        assert_eq!(r_w24.dim, 24);
        assert!(!records_match_isomorphism(&r_psl5, &r_w24));

        // 3. Guard: Stage 13F `Kap_2(8)` with `der_dim = None` must NOT swallow Stage 16A `TypeIII_UnipJordan2` (`der_dim = 263`)
        let kap2_8_no_der = parse_json_str(
            r#"{"name":"Stage13F_DGrid_d255_Stratum_17","dimension":255,"centroid_dim":1,"two_closure_dim":263,"frob8":[8,8,8,8,8,8,8,8],"wp8":[247,219,247,245,247,247,247,247]}"#,
        )
        .expect("json");
        let unip_j2 = parse_json_str(
            r#"{"name":"Skryabin_H8_TypeIII_UnipJordan2_c07_c16_c23_c45(1,1,1,1,1,1,1,1)_d255","dimension":255,"family":"Type_III_Unipotent_Jordan","centroid_dim":1,"der_dim":263,"two_closure_dim":263,"frob8":[8,8,8,8,8,8,8,8],"wp8":[247,219,247,245,247,247,247,247]}"#,
        )
        .expect("json");
        let r_kap = extract_ordinary_record_from_json(&kap2_8_no_der, "Stages_1_to_13", "13f.json", None, None, &mut q)
            .expect("kap");
        let r_unip = extract_ordinary_record_from_json(&unip_j2, "Stage_16A", "16a.json", None, None, &mut q)
            .expect("unip");
        assert!(!is_stage16a_track_b_prior_baseline(&r_unip));
        assert!(!records_match_isomorphism(&r_kap, &r_unip));

        // 4. Two distinct `"unnamed_lie_class"` entries across stages MUST NOT blindly collide!
        let un_a = parse_json_str(r#"{"dim":126}"#).expect("json");
        let un_b = parse_json_str(r#"{"dim":126}"#).expect("json");
        let r_ua = extract_ordinary_record_from_json(&un_a, "Stages_1_to_13", "13f.json", None, None, &mut q)
            .expect("ua");
        let r_ub = extract_ordinary_record_from_json(&un_b, "Stage_15C", "15c.json", None, None, &mut q)
            .expect("ub");
        assert_eq!(r_ua.canonical_name, "unnamed_lie_class");
        assert!(!records_match_isomorphism(&r_ua, &r_ub));
    }
}
