//! Rationals over i128 that panic on overflow (the solver catches it and answers unknown).

use std::cmp::Ordering;

use crate::problem::gcd;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Rat {
    pub n: i128,
    pub d: i128,
}

fn ck(x: Option<i128>) -> i128 {
    x.expect("i128 overflow")
}

impl Rat {
    pub const ZERO: Rat = Rat { n: 0, d: 1 };
    pub const ONE: Rat = Rat { n: 1, d: 1 };
    pub fn int(n: i128) -> Rat {
        Rat { n, d: 1 }
    }
    pub fn new(n: i128, d: i128) -> Rat {
        assert!(d != 0);
        let g = gcd(n, d).max(1);
        let s = if d < 0 { -1 } else { 1 };
        Rat { n: s * n / g, d: s * d / g }
    }
    pub fn is_zero(self) -> bool {
        self.n == 0
    }
    pub fn is_int(self) -> bool {
        self.d == 1
    }
    pub fn floor(self) -> i128 {
        self.n.div_euclid(self.d)
    }
    pub fn add(self, o: Rat) -> Rat {
        if self.d == o.d {
            return Rat::new(ck(self.n.checked_add(o.n)), self.d);
        }
        let g = gcd(self.d, o.d);
        let l = ck((self.d / g).checked_mul(o.d));
        let a = ck(self.n.checked_mul(l / self.d));
        let b = ck(o.n.checked_mul(l / o.d));
        Rat::new(ck(a.checked_add(b)), l)
    }
    pub fn neg(self) -> Rat {
        Rat { n: -self.n, d: self.d }
    }
    pub fn sub(self, o: Rat) -> Rat {
        self.add(o.neg())
    }
    pub fn mul(self, o: Rat) -> Rat {
        let g1 = gcd(self.n, o.d).max(1);
        let g2 = gcd(o.n, self.d).max(1);
        Rat::new(ck((self.n / g1).checked_mul(o.n / g2)), ck((self.d / g2).checked_mul(o.d / g1)))
    }
    pub fn div(self, o: Rat) -> Rat {
        self.mul(Rat::new(o.d, o.n))
    }
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, o: &Rat) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

impl Ord for Rat {
    fn cmp(&self, o: &Rat) -> Ordering {
        if self.d == o.d {
            return self.n.cmp(&o.n);
        }
        ck(self.n.checked_mul(o.d)).cmp(&ck(o.n.checked_mul(self.d)))
    }
}
