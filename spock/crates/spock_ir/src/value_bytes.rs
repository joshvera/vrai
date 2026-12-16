//! A compact binary encoding of [`Value`]s, for certificates with many states (F0014: a
//! certificate's nodes are held as one [`Table`]). Self-describing: one tag byte, then LEB128 varints (zigzag for `Int`), with
//! no field names, so a reader needs no types.
//!
//! | tag | value | then |
//! |---|---|---|
//! | 0, 1 | `Bool` false, true | |
//! | 2 | `Int` | zigzag varint |
//! | 3 | `Atom` | type, index |
//! | 4 | `Struct` | type, count, fields |
//! | 5 | `Ctor` | type, index, count, payload |
//! | 6, 7, 8 | `Tuple`, `Set`, `Seq` | count, elements |
//! | 9 | `Map` | count, then key and value of each entry |
//! | 10 | `BitVec` | byte length, the value as JSON |
//! | 11 | a [`Table`] entry | its index |
//!
//! The tags are a stored format: `tags_are_stable` pins them.

use std::collections::HashMap;

use crate::{TypeId, Value};

const FALSE: u8 = 0;
const TRUE: u8 = 1;
const INT: u8 = 2;
const ATOM: u8 = 3;
const STRUCT: u8 = 4;
const CTOR: u8 = 5;
const TUPLE: u8 = 6;
const SET: u8 = 7;
const SEQ: u8 = 8;
const MAP: u8 = 9;
const BITVEC: u8 = 10;
const REF: u8 = 11;

/// Check the whole value before writing any bytes or interning even its first child.
pub fn check_supported(v: &Value) -> Result<(), String> {
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Atom(..) | Value::BitVec(_) => Ok(()),
        Value::Struct(_, xs)
        | Value::Ctor(_, _, xs)
        | Value::Tuple(xs)
        | Value::Set(xs)
        | Value::Seq(xs) => xs.iter().try_for_each(check_supported),
        Value::Map(entries) => entries.iter().try_for_each(|(k, v)| {
            check_supported(k)?;
            check_supported(v)
        }),
        Value::Float(_) => Err("certificate encoding does not support Float".into()),
        Value::Rational(_) => Err("certificate encoding does not support Rational".into()),
        Value::Char(_) => Err("certificate encoding does not support Char".into()),
        Value::String(_) => Err("certificate encoding does not support String".into()),
    }
}

/// Appends `v`'s encoding to `out`, leaving it unchanged on error.
pub fn encode(v: &Value, out: &mut Vec<u8>) -> Result<(), String> {
    check_supported(v)?;
    let start = out.len();
    encode_value(v, out).inspect_err(|_| out.truncate(start))
}

fn encode_value(v: &Value, out: &mut Vec<u8>) -> Result<(), String> {
    match v {
        Value::Bool(b) => out.push(if *b { TRUE } else { FALSE }),
        Value::Int(i) => {
            out.push(INT);
            uvarint(((*i << 1) ^ (*i >> 63)) as u64, out);
        }
        Value::Atom(t, i) => {
            out.push(ATOM);
            uvarint(u64::from(t.0), out);
            uvarint(u64::from(*i), out);
        }
        Value::Struct(t, fields) => {
            out.push(STRUCT);
            uvarint(u64::from(t.0), out);
            all(fields, out)?;
        }
        Value::Ctor(t, i, payload) => {
            out.push(CTOR);
            uvarint(u64::from(t.0), out);
            uvarint(u64::from(*i), out);
            all(payload, out)?;
        }
        Value::Tuple(xs) => {
            out.push(TUPLE);
            all(xs, out)?;
        }
        Value::Set(xs) => {
            out.push(SET);
            all(xs, out)?;
        }
        Value::Seq(xs) => {
            out.push(SEQ);
            all(xs, out)?;
        }
        Value::Map(entries) => {
            out.push(MAP);
            uvarint(entries.len() as u64, out);
            for (k, x) in entries {
                encode_value(k, out)?;
                encode_value(x, out)?;
            }
        }
        Value::BitVec(b) => {
            out.push(BITVEC);
            let json = serde_json::to_vec(b).map_err(|e| e.to_string())?;
            uvarint(json.len() as u64, out);
            out.extend_from_slice(&json);
        }
        Value::Float(_) | Value::Rational(_) | Value::Char(_) | Value::String(_) => {
            return check_supported(v);
        }
    }
    Ok(())
}

fn all(xs: &[Value], out: &mut Vec<u8>) -> Result<(), String> {
    uvarint(xs.len() as u64, out);
    xs.iter().try_for_each(|x| encode_value(x, out))
}

/// Appends `n` as an unsigned LEB128 varint.
pub fn uvarint(mut n: u64, out: &mut Vec<u8>) {
    while n >= 0x80 {
        out.push((n as u8) | 0x80);
        n >>= 7;
    }
    out.push(n as u8);
}

/// Decodes one value from the front of `bytes`, and how many bytes it took.
pub fn decode(bytes: &[u8]) -> Result<(Value, usize), String> {
    let mut r = Reader { bytes, at: 0, table: None };
    let v = r.value()?;
    Ok((v, r.at))
}

struct Reader<'b> {
    bytes: &'b [u8],
    at: usize,
    /// Where tag 11 looks its entries up; without one, tag 11 is an error.
    table: Option<&'b Table>,
}

impl Reader<'_> {
    fn byte(&mut self) -> Result<u8, String> {
        let b = *self.bytes.get(self.at).ok_or("the value ends early")?;
        self.at += 1;
        Ok(b)
    }

    fn uvarint(&mut self) -> Result<u64, String> {
        let mut n = 0u64;
        for shift in (0..64).step_by(7) {
            let b = self.byte()?;
            n |= u64::from(b & 0x7f) << shift;
            if b & 0x80 == 0 {
                return Ok(n);
            }
        }
        Err("a varint is longer than 64 bits".into())
    }

    fn u32(&mut self) -> Result<u32, String> {
        u32::try_from(self.uvarint()?).map_err(|_| "an index is over 32 bits".to_owned())
    }

    fn all(&mut self) -> Result<Vec<Value>, String> {
        let n = self.uvarint()?;
        // Every element takes a byte at least: a count past the end is an error, not an
        // allocation.
        if n > (self.bytes.len() - self.at) as u64 {
            return Err("a count runs past the end".into());
        }
        (0..n).map(|_| self.value()).collect()
    }

    fn value(&mut self) -> Result<Value, String> {
        Ok(match self.byte()? {
            FALSE => Value::Bool(false),
            TRUE => Value::Bool(true),
            INT => {
                let z = self.uvarint()?;
                Value::Int(((z >> 1) as i64) ^ -((z & 1) as i64))
            }
            ATOM => Value::Atom(TypeId(self.u32()?), self.u32()?),
            STRUCT => Value::Struct(TypeId(self.u32()?), self.all()?),
            CTOR => Value::Ctor(TypeId(self.u32()?), self.u32()?, self.all()?),
            TUPLE => Value::Tuple(self.all()?),
            SET => Value::Set(self.all()?),
            SEQ => Value::Seq(self.all()?),
            MAP => {
                let n = self.uvarint()?;
                if n > (self.bytes.len() - self.at) as u64 {
                    return Err("a count runs past the end".into());
                }
                let mut entries = Vec::with_capacity(n as usize);
                for _ in 0..n {
                    entries.push((self.value()?, self.value()?));
                }
                Value::Map(entries)
            }
            BITVEC => {
                let n = self.uvarint()? as usize;
                let end = self.at.checked_add(n).filter(|e| *e <= self.bytes.len());
                let end = end.ok_or("a bit vector runs past the end")?;
                let b =
                    serde_json::from_slice(&self.bytes[self.at..end]).map_err(|e| e.to_string())?;
                self.at = end;
                Value::BitVec(b)
            }
            REF => {
                let id = self.u32()?;
                let table = self.table.ok_or("a table entry outside a table")?;
                if id as usize >= table.len() {
                    return Err(format!("table entry {id} is not there"));
                }
                table.get(id)
            }
            tag => return Err(format!("unknown value tag {tag}")),
        })
    }
}

/// Values stored once each, so states that share a sub-value share its bytes (hash-consing).
/// An entry is a value's encoding in which every compound child (a struct, constructor,
/// tuple, set, sequence or map) is tag 11 and the index of an earlier entry; `Bool`, `Int`,
/// `Atom` and `BitVec` children stay inline. A reader decodes the entries in order, each
/// child already decoded.
#[derive(Debug, Clone, Default)]
pub struct Table {
    /// Entry `i` is `bytes[ends[i - 1]..ends[i]]` (`0` before the first).
    ends: Vec<u64>,
    bytes: Vec<u8>,
    index: HashMap<Box<[u8]>, u32>,
}

impl Table {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.ends.len()
    }

    pub fn is_empty(&self) -> bool {
        self.ends.is_empty()
    }

    /// Each entry's end, in bytes.
    pub fn ends(&self) -> &[u64] {
        &self.ends
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    fn entry(&self, id: u32) -> &[u8] {
        let i = id as usize;
        let start = if i == 0 { 0 } else { self.ends[i - 1] as usize };
        &self.bytes[start..self.ends[i] as usize]
    }

    /// `v`'s entry, added with its compound parts if it is new.
    pub fn intern(&mut self, v: &Value) -> Result<u32, String> {
        check_supported(v)?;
        self.intern_value(v)
    }

    fn intern_value(&mut self, v: &Value) -> Result<u32, String> {
        let mut entry = Vec::new();
        let child = |t: &mut Self, x: &Value, out: &mut Vec<u8>| -> Result<(), String> {
            if compound(x) {
                out.push(REF);
                uvarint(u64::from(t.intern_value(x)?), out);
            } else {
                encode_value(x, out)?;
            }
            Ok(())
        };
        let children = |t: &mut Self, xs: &[Value], out: &mut Vec<u8>| {
            uvarint(xs.len() as u64, out);
            xs.iter().try_for_each(|x| child(t, x, out))
        };
        match v {
            Value::Struct(ty, xs) => {
                entry.push(STRUCT);
                uvarint(u64::from(ty.0), &mut entry);
                children(self, xs, &mut entry)?;
            }
            Value::Ctor(ty, i, xs) => {
                entry.push(CTOR);
                uvarint(u64::from(ty.0), &mut entry);
                uvarint(u64::from(*i), &mut entry);
                children(self, xs, &mut entry)?;
            }
            Value::Tuple(xs) => {
                entry.push(TUPLE);
                children(self, xs, &mut entry)?;
            }
            Value::Set(xs) => {
                entry.push(SET);
                children(self, xs, &mut entry)?;
            }
            Value::Seq(xs) => {
                entry.push(SEQ);
                children(self, xs, &mut entry)?;
            }
            Value::Map(kvs) => {
                entry.push(MAP);
                uvarint(kvs.len() as u64, &mut entry);
                for (k, x) in kvs {
                    child(self, k, &mut entry)?;
                    child(self, x, &mut entry)?;
                }
            }
            // A scalar on its own (a state that is one): stored as it is.
            _ => encode_value(v, &mut entry)?,
        }
        if let Some(&id) = self.index.get(entry.as_slice()) {
            return Ok(id);
        }
        let id = self.ends.len() as u32;
        self.bytes.extend_from_slice(&entry);
        self.ends.push(self.bytes.len() as u64);
        self.index.insert(entry.into_boxed_slice(), id);
        Ok(id)
    }

    /// Entry `id`, decoded.
    pub fn get(&self, id: u32) -> Value {
        let mut r = Reader { bytes: self.entry(id), at: 0, table: Some(self) };
        r.value().expect("entries this table encoded")
    }

    /// Drops the lookup index: no more entries are added.
    pub fn freeze(&mut self) {
        self.index = HashMap::new();
    }
}

/// Whether `v` is stored as a [`Table`] entry rather than inline.
pub fn compound(v: &Value) -> bool {
    !matches!(v, Value::Bool(_) | Value::Int(_) | Value::Atom(..) | Value::BitVec(_))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unsupported_values_leave_the_output_and_table_unchanged() {
        use crate::float::{FloatType, FloatVal};
        let mut table = Table::new();
        let id = table.intern(&sample()).unwrap();
        let before = table.clone();
        let mut out = vec![123, 45];
        for (bad, name) in [
            (Value::Float(FloatVal::nan(FloatType::F32)), "Float"),
            (Value::Rational(crate::Rational::from_i64(1)), "Rational"),
            (Value::Char('x'), "Char"),
            (Value::String("text".into()), "String"),
        ] {
            let first = Value::Seq(vec![Value::Int(77)]);
            for value in [
                bad.clone(),
                Value::Struct(TypeId(1), vec![first.clone(), bad.clone()]),
                Value::Ctor(TypeId(2), 0, vec![first.clone(), bad.clone()]),
                Value::Tuple(vec![first.clone(), bad.clone()]),
                Value::Set(vec![first.clone(), bad.clone()]),
                Value::Seq(vec![first.clone(), bad.clone()]),
                Value::Map(vec![(bad.clone(), first.clone())]),
                Value::Map(vec![(first.clone(), bad.clone())]),
                Value::Struct(TypeId(3), vec![first, Value::Seq(vec![Value::Tuple(vec![bad])])]),
            ] {
                let error = format!("certificate encoding does not support {name}");
                assert_eq!(encode(&value, &mut out), Err(error.clone()));
                assert_eq!(out, [123, 45]);
                assert_eq!(table.intern(&value), Err(error));
                assert_eq!(table.bytes, before.bytes);
                assert_eq!(table.ends, before.ends);
                assert_eq!(table.index, before.index);
            }
        }
        assert_eq!(table.intern(&sample()), Ok(id));
        assert_eq!(table.get(id), sample());
    }

    #[test]
    fn bit_vector_bytes_are_stable_inline_and_in_a_table() {
        let v = Value::BitVec("1u8".parse().unwrap());
        let json = br#"{"type":"u8","value":"1"}"#;
        let mut expected = vec![10, json.len() as u8];
        expected.extend_from_slice(json);
        let mut out = Vec::new();
        encode(&v, &mut out).unwrap();
        assert_eq!(out, expected);
        let mut table = Table::new();
        let id = table.intern(&v).unwrap();
        assert_eq!(table.bytes(), expected);
        assert_eq!(table.get(id), v);
    }

    fn sample() -> Value {
        Value::Struct(
            TypeId(3),
            vec![
                Value::Int(0),
                Value::Int(-1),
                Value::Int(i64::MIN),
                Value::Int(i64::MAX),
                Value::Bool(true),
                Value::Atom(TypeId(1), 2),
                Value::Ctor(TypeId(2), 1, vec![Value::Seq(vec![Value::Int(300)])]),
                Value::Tuple(vec![]),
                Value::Set(vec![Value::Bool(false)]),
                Value::Map(vec![(Value::Atom(TypeId(1), 0), Value::Int(7))]),
            ],
        )
    }

    #[test]
    fn values_round_trip() {
        let mut out = Vec::new();
        encode(&sample(), &mut out).unwrap();
        let (back, used) = decode(&out).unwrap();
        assert_eq!(back, sample());
        assert_eq!(used, out.len());
    }

    /// The tags were a file format (F0014's binary certificates, retired in F0018 M12).
    #[test]
    fn tags_are_stable() {
        let mut out = Vec::new();
        encode(&sample(), &mut out).unwrap();
        assert_eq!(
            out,
            [
                4, 3, 10, 2, 0, 2, 1, 2, 255, 255, 255, 255, 255, 255, 255, 255, 255, 1, 2, 254,
                255, 255, 255, 255, 255, 255, 255, 255, 1, 1, 3, 1, 2, 5, 2, 1, 1, 8, 1, 2, 216, 4,
                6, 0, 7, 1, 0, 9, 1, 3, 1, 0, 2, 14
            ]
        );
    }

    #[test]
    fn truncated_input_is_an_error() {
        let mut out = Vec::new();
        encode(&sample(), &mut out).unwrap();
        for n in 0..out.len() {
            assert!(decode(&out[..n]).is_err(), "{n}");
        }
        assert!(decode(&[4, 0, 200, 1]).is_err());
    }

    #[test]
    fn a_table_stores_shared_parts_once() {
        let mut t = Table::new();
        let a = t.intern(&sample()).unwrap();
        let size = t.bytes().len();
        let entries = t.len();
        assert_eq!(t.intern(&sample()).unwrap(), a);
        assert_eq!((t.bytes().len(), t.len()), (size, entries));
        assert_eq!(t.get(a), sample());
        let pair = Value::Tuple(vec![sample(), sample()]);
        let b = t.intern(&pair).unwrap();
        assert_eq!(t.len(), entries + 1);
        assert_eq!(t.get(b), pair);
        // Entry b: a tuple of two references to entry a.
        assert_eq!(&t.bytes()[size..], [6, 2, 11, a as u8, 11, a as u8]);
    }
}
