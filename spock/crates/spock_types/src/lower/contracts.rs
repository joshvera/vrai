//! F0026 step 1. Resolve references in the effective model, never as tuple values.
use crate::Contract;
use crate::lower::{Callable, Expr, ExprKind, Lowerer, R, err};
use spock_ir::{
    FnId, Ty, Type,
    bitvec::{BitVecType, IntWidth, Signedness},
};
use std::collections::HashSet;

const BYTE: Type =
    Type::BitVec(BitVecType { signedness: Signedness::Unsigned, width: IntWidth::W8 });

impl Lowerer<'_> {
    fn contract_fn(&mut self, e: &Expr) -> R<(FnId, Vec<Ty>, Ty)> {
        let (name, callable) = self.callable(e, "contracts")?;
        let Callable::Fn { id, params, ret } = callable else {
            return err(e.span, format!("{name} must be a pure function"));
        };
        Ok((id, params, ret))
    }

    fn predicate(&mut self, e: &Expr, role: &str, expected: &[Ty]) -> R<FnId> {
        let (id, params, ret) = self.contract_fn(e)?;
        if params != expected || self.program.ty(ret) != &Type::Bool {
            let args = expected.iter().map(|t| self.program.show(*t)).collect::<Vec<_>>();
            return err(e.span, format!("contract {role} must be fn({}) -> Bool", args.join(", ")));
        }
        Ok(id)
    }

    pub(super) fn contracts(&mut self, value: &Expr) -> R<Vec<Contract>> {
        let ExprKind::Seq(items) = &value.kind else {
            return err(value.span, "contracts requires a nonempty list of triples");
        };
        if items.is_empty() {
            return err(value.span, "contracts requires a nonempty list of triples");
        }
        let mut seen = HashSet::new();
        let mut requests = Vec::new();
        for item in items {
            let ExprKind::Tuple(parts) = &item.kind else {
                return err(item.span, "expected a contract triple (subject, admission, promise)");
            };
            let [f, p, q] = parts.as_slice() else {
                return err(item.span, "expected a contract triple (subject, admission, promise)");
            };
            let (subject, mut args, result) = self.contract_fn(f)?;
            if !seen.insert(subject) {
                return err(f.span, "duplicate contract for this function");
            }
            if !matches!(args.as_slice(), [t] if self.program.ty(*t) == &BYTE) {
                return err(f.span, "experimental contracts require one u8 input");
            }
            let admission = self.predicate(p, "admission", &args)?;
            args.push(result);
            let promise = self.predicate(q, "promise", &args)?;
            requests.push(Contract { subject, admission, promise });
        }
        Ok(requests)
    }
}
