//! A compact binary encoding of [`Value`]s, for certificates with many states (F0014 binary
//! certificates). Self-describing: one tag byte, then LEB128 varints (zigzag for `Int`), with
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
//!
//! The tags are a stored format: `tags_are_stable` pins them.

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

/// Appends `v`'s encoding to `out`.
pub fn encode(v: &Value, out: &mut Vec<u8>) {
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
            all(fields, out);
        }
        Value::Ctor(t, i, payload) => {
            out.push(CTOR);
            uvarint(u64::from(t.0), out);
            uvarint(u64::from(*i), out);
            all(payload, out);
        }
        Value::Tuple(xs) => {
            out.push(TUPLE);
            all(xs, out);
        }
        Value::Set(xs) => {
            out.push(SET);
            all(xs, out);
        }
        Value::Seq(xs) => {
            out.push(SEQ);
            all(xs, out);
        }
        Value::Map(entries) => {
            out.push(MAP);
            uvarint(entries.len() as u64, out);
            for (k, x) in entries {
                encode(k, out);
                encode(x, out);
            }
        }
        Value::BitVec(b) => {
            out.push(BITVEC);
            let json = serde_json::to_vec(b).expect("a bit vector is JSON");
            uvarint(json.len() as u64, out);
            out.extend_from_slice(&json);
        }
    }
}

fn all(xs: &[Value], out: &mut Vec<u8>) {
    uvarint(xs.len() as u64, out);
    for x in xs {
        encode(x, out);
    }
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
    let mut r = Reader { bytes, at: 0 };
    let v = r.value()?;
    Ok((v, r.at))
}

struct Reader<'b> {
    bytes: &'b [u8],
    at: usize,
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
                let b = serde_json::from_slice(&self.bytes[self.at..end]).map_err(|e| e.to_string())?;
                self.at = end;
                Value::BitVec(b)
            }
            tag => return Err(format!("unknown value tag {tag}")),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
        encode(&sample(), &mut out);
        let (back, used) = decode(&out).unwrap();
        assert_eq!(back, sample());
        assert_eq!(used, out.len());
    }

    /// The tags are written to certificate files and read by `formal/Cert`.
    #[test]
    fn tags_are_stable() {
        let mut out = Vec::new();
        encode(&sample(), &mut out);
        assert_eq!(
            out,
            [
                4, 3, 10, 2, 0, 2, 1, 2, 255, 255, 255, 255, 255, 255, 255, 255, 255, 1, 2, 254,
                255, 255, 255, 255, 255, 255, 255, 255, 1, 1, 3, 1, 2, 5, 2, 1, 1, 8, 1, 2, 216,
                4, 6, 0, 7, 1, 0, 9, 1, 3, 1, 0, 2, 14
            ]
        );
    }

    #[test]
    fn truncated_input_is_an_error() {
        let mut out = Vec::new();
        encode(&sample(), &mut out);
        for n in 0..out.len() {
            assert!(decode(&out[..n]).is_err(), "{n}");
        }
        assert!(decode(&[4, 0, 200, 1]).is_err());
    }
}
