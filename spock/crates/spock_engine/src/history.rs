//! Experimental F0027 history cover. Only states reached by the preceding
//! search can become roots. Never carry a store-relative Word across searches.

use crate::{
    State, Value,
    layout::Layout,
    rt::{Error, Heap},
    word::Word,
};

use spock_ir::{
    Action, ActionId, Builtin, CarrierPath, CoverGoal, Domain, Expr, ExprKind, Local, LocalId,
    Program, Step, Type,
};

pub(crate) struct Seeds<'a> {
    pub probe: Option<ActionId>,
    pub limit: usize,
    pub roots: Option<&'a [State]>,
}

/// Inverse of report::decode_fields, including nested flattened structs and
/// finite-domain maps. Every stage compiles against a fresh value store.
pub(crate) fn encode(layout: &Layout, heap: &mut Heap, state: &State) -> Result<Vec<Word>, Error> {
    fn place(
        layout: &Layout,
        heap: &mut Heap,
        slots: &mut [Word],
        i: usize,
        value: &Value,
    ) -> Result<(), Error> {
        let at = layout.fields[i];
        if let Some((first, n)) = at.parts {
            let Value::Struct(_, parts) = value else {
                return Err(Error::new("expected a struct in a history seed"));
            };
            if parts.len() != n as usize {
                return Err(Error::new("wrong struct width in a history seed"));
            }
            for (j, part) in parts.iter().enumerate() {
                place(layout, heap, slots, first as usize + j, part)?;
            }
        } else {
            let word = crate::trace::encode(heap, value).map_err(Error::new)?;
            let start = at.slot as usize;
            if let Some(keys) = at.keys {
                if !layout.domains[keys as usize].spread(
                    heap.store,
                    word,
                    &mut slots[start..start + at.width as usize],
                ) {
                    return Err(Error::new("map key outside its domain in a history seed"));
                }
            } else {
                slots[start] = word;
            }
        }
        Ok(())
    }
    let mut slots = vec![Word::ABSENT; layout.slots];
    for (i, value) in state.fields.iter().enumerate() {
        place(layout, heap, &mut slots, i, value)?;
    }
    Ok(slots)
}

/// Compile an observation separately from next. It can neither enable a
/// deadlocked workload nor interfere with its real step constraints.
fn augment(p: &mut Program, goal: &CoverGoal) -> ActionId {
    let span = goal.span;
    let state = p.intern(Type::Def(p.state));
    let this = Expr { kind: ExprKind::Local(LocalId(0)), ty: state, span };
    let mut locals = vec![Local { name: "self".into(), ty: state, span }];
    let (CarrierPath::Field(i) | CarrierPath::Keyed(i)) = goal.carrier;
    let ty = p.state_fields()[i as usize].ty;
    let field = Expr { kind: ExprKind::Field(Box::new(this.clone()), i), ty, span };
    let mut domain = None;
    let receiver = if let Type::Map(key, value) = *p.ty(ty) {
        locals.push(Local { name: "key".into(), ty: key, span });
        domain = Some(Domain::Set(Expr {
            kind: ExprKind::Builtin(Builtin::Keys, vec![field.clone()]),
            ty: p.intern(Type::Set(key)),
            span,
        }));
        let k = Expr { kind: ExprKind::Local(LocalId(1)), ty: key, span };
        Expr { kind: ExprKind::Index(Box::new(field), Box::new(k)), ty: value, span }
    } else {
        field
    };
    let boolean = p.intern(Type::Bool);
    let read = Expr { kind: ExprKind::Call(goal.pred, vec![receiver]), ty: boolean, span };
    let cond = Expr { kind: ExprKind::Builtin(Builtin::Defined, vec![read]), ty: boolean, span };
    let probe = ActionId(p.actions.len() as u32);
    p.actions.push(Action {
        name: format!("{}@history", goal.name),
        params: locals.len() as u32,
        locals: locals.clone(),
        body: Step::If {
            cond,
            then: Box::new(Step::Yield(this.clone())),
            otherwise: Box::new(Step::Stop),
        },
        span,
        op: None,
    });
    let Some(domain) = domain else { return probe };
    // The tail call exposes the winning key as the stutter's argument.
    let entry = ActionId(p.actions.len() as u32);
    let key = Expr { kind: ExprKind::Local(LocalId(1)), ty: locals[1].ty, span };
    locals.push(Local { name: "observed".into(), ty: state, span });
    let result = Expr { kind: ExprKind::Local(LocalId(2)), ty: state, span };
    p.actions.push(Action {
        name: format!("{}@keys", goal.name),
        params: 1,
        locals,
        body: Step::OneOf {
            local: LocalId(1),
            domain,
            then: Box::new(Step::Bind {
                local: LocalId(2),
                action: probe,
                args: vec![this, key],
                then: Box::new(Step::Yield(result)),
            }),
        },
        span,
        op: None,
    });
    entry
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Options, Outcome};

    #[test]
    fn seeded_cover_rechecks_constraints_and_deduplicates_roots() {
        let p = spock_types::load(
            "seed.spock",
            "
            struct State { n: Int }
            impl State {
                action init() -> State { State { n: 0 } }
                action step(self) -> State { State { n: self.n + 1 } }
                fn small(self) -> Bool { self.n <= 4 }
            }
            model m { init = State::init; next = State::step; constraints = [State::small]; }
        ",
            Some("m"),
        )
        .unwrap();
        let roots =
            [8, 3, 3].map(|n| State { fields: vec![Value::Int(n)], action: None, args: vec![] });
        for workers in [1, 4] {
            let options = Options { workers, progress: false, ..Options::exact() };
            let (report, _) = crate::search::cover_from(
                &p,
                &options,
                &Seeds { roots: Some(&roots), probe: None, limit: 1 },
            );
            assert_eq!(report.outcome, Outcome::Ok);
            assert_eq!(report.distinct, 2);
        }
    }
}
