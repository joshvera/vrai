//! A minimal SMT-LIB2 s-expression reader.

use std::rc::Rc;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum S {
    Atom(Rc<str>),
    List(Rc<[S]>),
}

impl S {
    pub fn atom(&self) -> Option<&str> {
        match self {
            S::Atom(a) => Some(a),
            S::List(_) => None,
        }
    }
    pub fn list(&self) -> Option<&[S]> {
        match self {
            S::List(l) => Some(l),
            S::Atom(_) => None,
        }
    }
    pub fn head(&self) -> Option<&str> {
        self.list().and_then(|l| l.first()).and_then(S::atom)
    }
}

impl std::fmt::Display for S {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            S::Atom(a) => write!(f, "{a}"),
            S::List(l) => {
                write!(f, "(")?;
                for (i, x) in l.iter().enumerate() {
                    if i > 0 {
                        write!(f, " ")?;
                    }
                    write!(f, "{x}")?;
                }
                write!(f, ")")
            }
        }
    }
}

/// Parses every top-level s-expression in `text`.
pub fn parse_all(text: &str) -> Result<Vec<S>, String> {
    let b = text.as_bytes();
    let mut i = 0;
    let mut stack: Vec<Vec<S>> = vec![Vec::new()];
    while i < b.len() {
        let c = b[i];
        match c {
            b';' => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            b'(' => {
                stack.push(Vec::new());
                i += 1;
            }
            b')' => {
                let done = stack.pop().ok_or("unbalanced )")?;
                stack.last_mut().ok_or("unbalanced )")?.push(S::List(done.into()));
                i += 1;
            }
            c if c.is_ascii_whitespace() => i += 1,
            b'|' => {
                let start = i;
                i += 1;
                while i < b.len() && b[i] != b'|' {
                    i += 1;
                }
                i += 1;
                stack.last_mut().unwrap().push(S::Atom(text[start..i].into()));
            }
            b'"' => {
                let start = i;
                i += 1;
                while i < b.len() && b[i] != b'"' {
                    i += 1;
                }
                i += 1;
                stack.last_mut().unwrap().push(S::Atom(text[start..i].into()));
            }
            _ => {
                let start = i;
                while i < b.len() && !b[i].is_ascii_whitespace() && b[i] != b'(' && b[i] != b')' {
                    i += 1;
                }
                stack.last_mut().unwrap().push(S::Atom(text[start..i].into()));
            }
        }
    }
    if stack.len() != 1 {
        return Err("unbalanced (".into());
    }
    Ok(stack.pop().unwrap())
}
