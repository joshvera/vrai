//! The single supported model pair and its state and event maps.
use crate::{code, rt, trace, vm};
use spock_ir::{Field, Model, Program, Type, TypeDefKind, Value};

pub const EXACT: &str = "State::exact_tally";

pub fn load(name: &str, source: &str) -> Result<Program, String> {
    let p = spock_types::load("model/sync.spock", source, Some(name))
        .map_err(|e| format!("lowering {name}: {e:?}"))?;
    let m = &p.model;
    let (next, actions, predicates): (_, &[_], &[_]) = match name {
        "server" => ("State::submissions", &["State::submit"], &[EXACT]),
        "system" => (
            "State::next",
            &[
                "State::increment",
                "State::send",
                "State::retry",
                "State::deliver",
                "State::drop",
                "State::refresh",
            ],
            &[EXACT, "State::consistent_clients", "State::display_never_falls"],
        ),
        _ => return Err(format!("unsupported model {name}")),
    };
    // All other settings must be absent, including constraints, fairness, views,
    // symmetry, hidden actions, custom roles, logs and terminal predicates.
    let expected = Model {
        name: name.into(),
        init: m.init,
        next: m.next,
        invariants: m.invariants.clone(),
        deadlock: true,
        span: m.span,
        ..Model::default()
    };
    let steps = trace::step_actions(&p);
    if *m != expected
        || p.derived.is_some()
        || p.actions[m.init.index()].name != "State::init"
        || p.actions[m.next.index()].name != next
        || steps.len() != actions.len()
        || !actions.iter().all(|a| steps.iter().any(|s| s == a))
        || !m
            .invariants
            .iter()
            .map(|id| p.fns[id.index()].name.as_str())
            .eq(predicates.iter().copied())
    {
        return Err(format!("unsupported {name} configuration"));
    }
    let fields = p.state_fields();
    let names = |fields: &[Field], expected: &[&str]| {
        fields.iter().map(|f| f.name.as_str()).eq(expected.iter().copied())
    };
    let handler = |field: &Field, binding: &str, paths: &[&str]| {
        let Type::Def(id) = p.ty(field.ty) else { return false };
        let def = p.def(*id);
        def.name == binding && matches!(&def.kind, TypeDefKind::Struct(fs) if names(fs,paths))
    };
    if !names(fields, &["store", "delivered", "local", "sent", "ack", "display", "peak", "net"])
        || !handler(&fields[0], "Tally", &["total", "counts"])
        || !handler(&fields[7], "Lossy", &["pending"])
    {
        return Err(format!(
            "projection error: {name} requires Tally(store.total, store.counts), delivered, client fields and Lossy(net.pending)"
        ));
    }
    Ok(p)
}

#[derive(Clone, Debug, Default, Hash, Eq, PartialEq)]
pub struct TallyState {
    pub total: i64,
    pub counts: [i64; 2],
    pub delivered: [i64; 2],
    local: [i64; 2],
    sent: [i64; 2],
    ack: [i64; 2],
    display: [i64; 2],
    peak: [i64; 2],
    pending: Vec<[i64; 2]>,
}

fn pair(values: &[Value]) -> rt::Result<[i64; 2]> {
    match values {
        [Value::Int(a), Value::Int(b)] => Ok([*a, *b]),
        _ => Err(rt::Error::new("projection error: expected two integers")),
    }
}

impl TallyState {
    pub fn decode(fields: &[Value]) -> rt::Result<Self> {
        use Value::{Int, Seq, Set, Struct, Tuple};
        let [
            Struct(_, store),
            Seq(delivered),
            Seq(local),
            Seq(sent),
            Seq(ack),
            Seq(display),
            Seq(peak),
            Struct(_, net),
        ] = fields
        else {
            return Err(rt::Error::new("projection error: malformed State"));
        };
        let ([Int(total), Seq(counts)], [Set(pending)]) = (store.as_slice(), net.as_slice()) else {
            return Err(rt::Error::new("projection error: malformed Tally or Lossy"));
        };
        // VM sets are canonical, ordered by value. No heap words or local type IDs escape.
        let pending = pending
            .iter()
            .map(|m| match m {
                Tuple(p) => pair(p),
                _ => Err(rt::Error::new("projection error: malformed Message")),
            })
            .collect::<rt::Result<_>>()?;
        Ok(Self {
            total: *total,
            counts: pair(counts)?,
            delivered: pair(delivered)?,
            local: pair(local)?,
            sent: pair(sent)?,
            ack: pair(ack)?,
            display: pair(display)?,
            peak: pair(peak)?,
            pending,
        })
    }

    pub fn image(&self) -> Self {
        Self {
            total: self.total,
            counts: self.counts,
            delivered: self.delivered,
            ..Self::default()
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Event {
    Increment(i64),
    Send(i64),
    Retry(i64),
    Deliver(i64, i64),
    Drop(i64, i64),
    Refresh(i64),
    Submit(i64, i64),
}

impl Event {
    pub fn decode(
        p: &Program,
        site: &code::Site,
        emitted: vm::Emitted<'_>,
        heap: &rt::Heap,
    ) -> rt::Result<Self> {
        use code::Arg::Reg;
        // Like trace::args_of, read the innermost site's arguments after self.
        // Tally has only integer arguments, never Cur or Next.
        let arg = |r: u32| heap.as_int(emitted.regs[r as usize]);
        let name = p.actions[site.action as usize].name.as_str();
        match (name, site.args.as_slice()) {
            ("State::increment", [Reg(d)]) => Ok(Self::Increment(arg(*d))),
            ("State::send", [Reg(d)]) => Ok(Self::Send(arg(*d))),
            ("State::retry", [Reg(d)]) => Ok(Self::Retry(arg(*d))),
            ("State::refresh", [Reg(d)]) => Ok(Self::Refresh(arg(*d))),
            ("State::deliver", [Reg(d), Reg(c)]) => Ok(Self::Deliver(arg(*d), arg(*c))),
            ("State::drop", [Reg(d), Reg(c)]) => Ok(Self::Drop(arg(*d), arg(*c))),
            ("State::submit", [Reg(d), Reg(c)]) => Ok(Self::Submit(arg(*d), arg(*c))),
            _ => Err(rt::Error::new(format!("unsupported event {name}"))),
        }
    }

    pub fn mapped(self) -> Result<Option<Self>, String> {
        match self {
            Self::Deliver(d, c) => Ok(Some(Self::Submit(d, c))),
            Self::Increment(_)
            | Self::Send(_)
            | Self::Retry(_)
            | Self::Drop(..)
            | Self::Refresh(_) => Ok(None),
            Self::Submit(..) => Err("unsupported system submission".into()),
        }
    }
}

impl std::fmt::Display for Event {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (name, d, c) = match *self {
            Self::Increment(d) => ("increment", d, None),
            Self::Send(d) => ("send", d, None),
            Self::Retry(d) => ("retry", d, None),
            Self::Refresh(d) => ("refresh", d, None),
            Self::Deliver(d, c) => ("deliver", d, Some(c)),
            Self::Drop(d, c) => ("drop", d, Some(c)),
            Self::Submit(d, c) => ("submit", d, Some(c)),
        };
        let device = match d {
            0 => "A".into(),
            1 => "B".into(),
            _ => d.to_string(),
        };
        write!(f, "{name}({device}")?;
        if let Some(c) = c {
            write!(f, ",{c}")?;
        }
        write!(f, ")")
    }
}
