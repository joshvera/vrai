//! Experimental abstract sends (#385). An adapter designates one of the
//! sends of a named step. Lower to F0014's ordered operation patterns so the
//! engine checks the message on the same transition as every other observation.

use serde_json::Value as Json;
use spock_ir::{Event, OpSeen, Program, Seen, Trace, Value};
use spock_syntax::{Diagnostic, Span};

use crate::trace::{Line, R, Reader, lines};

/// Bound the total expansion before allocating patterns. A short JSON line
/// must not be able to request an arbitrary number of argument slots.
const MAX_ARGUMENT_SLOTS: usize = 65_536;

/// Read a single JSON trace with at least one experimental `abstract_send`.
/// `designated` counts from zero. The message is the complete argument list
/// after the carrier, not the result the handler returns to the sender.
pub fn experimental_abstract_sends(
    program: &Program,
    path: &str,
    text: &str,
) -> Result<Trace, Vec<Diagnostic>> {
    let reader = Reader::new(program, false);
    let mut events = Vec::new();
    let mut remaining = MAX_ARGUMENT_SLOTS;
    for line in lines(text).iter().filter(|l| !l.ignored()) {
        let event = reader
            .batch_line(line, events.is_empty(), &mut remaining)
            .map_err(|d| vec![d.in_file(path)])?;
        events.push(event);
    }
    if remaining == MAX_ARGUMENT_SLOTS {
        let message = "--experimental-abstract-sends requires at least one `abstract_send`";
        return Err(vec![Diagnostic::new(Span::new(0, text.len()), message).in_file(path)]);
    }
    Ok(reader.trace(events))
}

impl Reader<'_> {
    fn batch_line(&self, line: &Line, first: bool, remaining: &mut usize) -> R<Event> {
        let mut object = Self::json_object(line)?;
        let batch = object.remove("abstract_send");
        let fail = |s: &str| Diagnostic::new(line.span(), s);
        if object.contains_key("line") {
            return Err(fail("abstract sends require direct events, not mapped log lines"));
        }
        if batch.is_some() && (first || object.contains_key("ops")) {
            return Err(fail("`abstract_send` needs a step after init with no separate `ops`"));
        }
        let mut event = self.json_event(line, first, &object)?;
        // Init checks ops directly. Later, an unnamed event can match a
        // stutter and the log action maps events without checking their ops.
        if !first && (batch.is_some() || event.ops.is_some()) {
            let Some((id, _)) = &event.action else {
                return Err(fail("steps with `ops` or `abstract_send` require a named action"));
            };
            if Some(*id) == self.program.model.log {
                return Err(fail("the model's log action cannot check `ops` or `abstract_send`"));
            }
        }
        if let Some(batch) = batch {
            event.ops = Some(
                self.send_patterns(batch, remaining)
                    .map_err(|m| fail(&format!("abstract_send: {m}")))?,
            );
        }
        Ok(event)
    }

    fn send_patterns(&self, batch: Json, remaining: &mut usize) -> Result<Vec<OpSeen>, String> {
        let Json::Object(mut fields) = batch else {
            return Err("expected an object with op, args, count and designated".into());
        };
        let number = |v: Option<Json>| v?.as_u64().and_then(|n| usize::try_from(n).ok());
        let count = number(fields.remove("count"))
            .filter(|&n| n > 0)
            .ok_or("count must be a positive integer")?;
        let designated = number(fields.remove("designated"))
            .filter(|&n| n < count)
            .ok_or("designated must be a zero-based index less than count")?;
        if fields.keys().any(|k| k != "op" && k != "args") {
            return Err("only op, args, count and designated are allowed".into());
        }
        let wire = Json::Object(fields);
        let observed = self.json_op(&wire, 0)?;
        let site = self.program.actions.get(observed.action.index()).and_then(|a| a.op.as_ref());
        if !site.is_some_and(|s| s.op == "send" && !s.constructs())
            || observed.field.is_none()
            || self.program.op_key_ty(observed.action, observed.field).is_some()
        {
            return Err("op must name a non-keyed field's send operation, as net.send".into());
        }
        let args = wire.get("args").and_then(Json::as_array).ok_or("missing message args")?;
        if args.is_empty()
            || args.len() != observed.args.len()
            || !args
                .iter()
                .zip(&observed.args)
                .all(|(raw, arg)| matches!(arg, Seen::Is(value) if complete(raw, value)))
        {
            return Err("args must give the whole message as scalars or complete records".into());
        }
        let slots = count.checked_mul(args.len()).and_then(|n| remaining.checked_sub(n));
        *remaining = slots.ok_or_else(|| {
            format!("trace exceeds {MAX_ARGUMENT_SLOTS} abstract send argument slots")
        })?;

        // Spec-only sends still have to occur, on this carrier and in this
        // order. Only the designated send carries the observation.
        let unseen = OpSeen {
            action: observed.action,
            field: observed.field,
            args: vec![Seen::Unknown; args.len()],
            res: Seen::Unknown,
            on: Seen::Unknown,
        };
        let mut patterns = vec![unseen; count];
        patterns[designated] = observed;
        Ok(patterns)
    }
}

// The ordinary state reader supports partial observations and can set
// derived fields aside. A message must account for every supplied field.
fn complete(raw: &Json, value: &Value) -> bool {
    match (raw, value) {
        (Json::Object(fields), Value::Struct(_, values)) => {
            fields.len() == values.len() && !values.is_empty() && values.iter().all(scalar)
        }
        (_, v) => scalar(v),
    }
}

fn scalar(value: &Value) -> bool {
    matches!(
        value,
        Value::Bool(_) | Value::Int(_) | Value::Atom(..) | Value::String(_) | Value::Char(_)
    )
}
