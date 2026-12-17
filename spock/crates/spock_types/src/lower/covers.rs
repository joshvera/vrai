//! F0027. Resolve the model's ladder while effect bindings and spec markers are available.
use crate::lower::traits::TraitEffects;
use crate::lower::{Callable, Lowerer, R, err};
use spock_ir::{CarrierPath, CoverGoal, Type};
use spock_syntax::ast::{Expr, ExprKind, SelfMode};

impl Lowerer<'_> {
    pub(super) fn lower_covers(
        &mut self,
        value: &Expr,
        effects: &TraitEffects,
    ) -> R<Vec<CoverGoal>> {
        let mut goals = Vec::new();
        for e in self.list(value) {
            let name = match &e.kind {
                ExprKind::Path(path) => self.qualify(path),
                ExprKind::GenericPath { path, type_args, member: Some(member) } => {
                    let (key, _) = self.instantiate_generic_trait(path, type_args, e.span)?;
                    format!("{key}::{}", member.text)
                }
                _ => return err(e.span, "expected a cover goal of the form Interface::goal"),
            };
            let Some((interface, method)) = name.rsplit_once("::") else {
                return err(e.span, "expected a cover goal of the form Interface::goal");
            };
            let mut fields = effects
                .fields
                .iter()
                .filter(|(state, _, key)| *state == self.program.state && key == interface);
            let Some((_, index, _)) = fields.next() else {
                return err(e.span, format!("no bound effect carrier in the state for {name}"));
            };
            if fields.next().is_some() {
                return err(
                    e.span,
                    format!("ambiguous cover {name}: multiple carriers for {interface}"),
                );
            }
            let Some(field) =
                self.program.state_fields().get(*index as usize).filter(|f| f.is_ghost())
            else {
                return err(
                    e.span,
                    format!("cover {name} requires a ghost carrier for {interface}"),
                );
            };
            let (carrier, handler) = match self.program.ty(field.ty) {
                Type::Map(_, value) => (CarrierPath::Keyed(*index), *value),
                _ => (CarrierPath::Field(*index), field.ty),
            };
            // Generic and imported effects use qualified impl keys. Lifted effects
            // and handler-specific reads use the concrete handler's inherent method.
            let key = self
                .traits
                .get(interface)
                .and_then(|t| t.methods.get(method))
                .map(|sig| sig.impl_key.clone())
                .unwrap_or_else(|| format!("{}::{method}", self.program.show(handler)));
            let pred = match self.callables.get(&key) {
                Some(Callable::Fn { id, params, ret })
                    if self.spec_fns.contains(id)
                        && self.fn_self_mode.get(id) == Some(&SelfMode::Borrow)
                        && params.as_slice() == [handler]
                        && matches!(self.program.ty(*ret), Type::Bool) =>
                {
                    *id
                }
                _ => {
                    return err(
                        e.span,
                        format!("cover {name} requires a bound spec fn {method}(&self) -> Bool"),
                    );
                }
            };
            goals.push(CoverGoal { name, pred, carrier, span: self.sp(e.span) });
        }
        Ok(goals)
    }
}
