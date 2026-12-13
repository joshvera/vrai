//! Observed rows and model witnesses use different representations. In
//! particular, why.step is a model successor, never the observed failure.
use super::{Manifest, Mapping, Program, Result, decode};
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value, json};
use spock_ir::Seen;
use spock_report::json::{TraceCoverage, value_json};

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Done {
    pub failure: String,
    pub seed: u64,
    pub step: usize,
    pub inputs: Vec<Input>,
    pub trace: String,
    pub message: String,
}

#[derive(Deserialize, Serialize, PartialEq, Debug)]
#[serde(deny_unknown_fields)]
pub(super) struct Input {
    pub action: String,
    pub args: Vec<Value>,
}

#[derive(Deserialize, Serialize, Debug, PartialEq)]
#[serde(deny_unknown_fields)]
pub(super) struct Observation {
    pub action: String,
    pub args: Vec<Value>,
    pub state: Value,
}

fn projection(mapping: &Mapping, state: &Value, initial: bool) -> Result<()> {
    for field in mapping.fields() {
        if field.split('.').try_fold(state, |v, k| v.get(k)).is_none_or(Value::is_null) {
            return Err(format!("missing state.{field}").into());
        }
    }
    // M1 checks exact widths, keys, reset values and sorted bounded queue pairs.
    mapping.check_state(state, initial)?;
    match mapping {
        Mapping::Cache => {
            for field in mapping.fields() {
                for key in ["a", "b", "c"] {
                    let value = &state[*field][key];
                    if !value.is_null() && !matches!(value.as_str(), Some("x" | "y")) {
                        return Err("invalid cache value".into());
                    }
                }
            }
        }
        Mapping::TallyServer | Mapping::TallySystem => {
            let store = &state["store"];
            let counts = |value: &Value| -> Result<()> {
                let pair: [u32; 2] = serde_json::from_value(value.clone())?;
                if pair.iter().any(|n| *n > 3) {
                    return Err("count outside 0..=3".into());
                }
                Ok(())
            };
            store["total"].as_i64().ok_or("expected integer store.total")?;
            counts(&store["counts"])?;
            if matches!(mapping, Mapping::TallySystem) {
                for key in ["local", "sent", "ack"] {
                    counts(&state[key])?;
                }
                let _: [i64; 2] = serde_json::from_value(state["display"].clone())?;
            }
        }
    }
    Ok(())
}

impl Done {
    pub(super) fn validate(
        &self,
        m: &Manifest,
        program: &Program,
    ) -> Result<(String, Observation)> {
        if self.failure != "conformance"
            || self.seed != m.seed
            || self.step != m.step
            || self.inputs.len() != m.applies
            || self.trace.is_empty()
            || self.trace.split('\n').count() != m.events
        {
            return Err("done disagrees with campaign or terminal counts".into());
        }
        let mut trace = String::new();
        let mut last = None;
        for (index, line) in self.trace.split('\n').enumerate() {
            let number = index + 1;
            let mut row: serde_json::Map<String, Value> = decode(line.as_bytes())?;
            // #234. Only the empty wire observation list can be discarded.
            if let Some(saw) = row.remove("saw")
                && !saw.as_array().is_some_and(Vec::is_empty)
            {
                return Err("unsupported hooks".into());
            }
            let text = serde_json::to_string(&row)?;
            let state = row.remove("state").ok_or("missing state")?;
            projection(&m.mapping, &state, index == 0).map_err(|e| format!("row {number}: {e}"))?;
            if index == 0 {
                if !row.is_empty() {
                    return Err("expected only the initial state".into());
                }
            } else {
                let input: Input = serde_json::from_value(Value::Object(row))?;
                if Some(&input) != self.inputs.get(index - 1)
                    || !m
                        .driver
                        .alphabet
                        .1
                        .iter()
                        .any(|(a, b)| *a == input.action && *b == input.args)
                {
                    return Err(format!("input disagrees with row {number} or alphabet").into());
                }
                last = Some(Observation { action: input.action, args: input.args, state });
                trace.push('\n');
            }
            spock_types::trace_line(program, &text, u32::try_from(number)?, index == 0)
                .map_err(|e| format!("row {number}: {}", e.message))?;
            trace.push_str(&text);
        }
        Ok((trace, last.ok_or("missing failing apply")?))
    }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Report {
    pub version: u32,
    pub mode: String,
    pub search: String,
    pub model: String,
    pub spec: String,
    pub trace: String,
    pub outcome: Outcome,
    pub unchecked: Vec<Value>,
    pub states: usize,
    pub matched: usize,
    pub most: usize,
    pub generated: u64,
    pub seconds: serde_json::Number,
    pub(super) behavior: Vec<MatchedStep>,
    pub(super) coverage: TraceCoverage,
}

// The plain trace profile has neither log names nor multi-part log steps.
// Only init is actionless here. Every post-init observation names a took action.
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct MatchedStep {
    pub(super) line: Option<u32>,
    pub(super) action: Option<String>,
    pub(super) args: Vec<Value>,
    state: Map<String, Value>,
}

impl MatchedStep {
    fn validate(&self, program: &Program, number: u32, steps: &[String]) -> Result<()> {
        // Match the producer's Init, Hidden and Event variants. Stutter requires
        // an unnamed event, which Done::validate excludes in this profile.
        match (number, self.line, &self.action) {
            (1, Some(1), None) if self.args.is_empty() => {}
            (1, _, _) => return Err("expected initial report step at line 1".into()),
            (_, None, None) => return Err("hidden report step requires an action".into()),
            (_, Some(_), None) => return Err("named took event cannot stutter".into()),
            (_, _, Some(_)) => {}
        }

        // Reuse the model's type checker, then require whole values in the
        // producer's encoding. Trace input alone also admits partial observations,
        // abbreviated names, and object shorthand for maps.
        let row = json!({"action": self.action, "args": self.args, "state": self.state});
        let event = spock_types::trace_line(program, &row.to_string(), number, number == 1)
            .map_err(|e| format!("report behavior: {}", e.message))?;
        let whole = |seen: &Seen, raw: &Value| matches!(seen, Seen::Is(v) if value_json(program, v) == *raw);
        if let Some((id, args)) = event.action {
            let action = program.actions.get(id.index()).ok_or("unknown report action")?;
            if self.line.is_none() && !program.model.role(id).hidden() {
                return Err("report action is not hidden in this model".into());
            }
            if !steps.contains(&action.name) {
                return Err("report action is not a model step".into());
            }
            if self.action.as_ref() != Some(&action.name)
                || !args.iter().zip(&self.args).all(|(arg, raw)| whole(arg, raw))
            {
                return Err("invalid report behavior action".into());
            }
        }
        let Seen::Fields(fields) = event.state else {
            return Err("expected report behavior state".into());
        };
        if self.state.len() != program.state_fields().len()
            || !program.state_fields().iter().zip(&fields).all(|(field, seen)| {
                self.state.get(&field.name).is_some_and(|raw| whole(seen, raw))
            })
        {
            return Err("invalid report behavior state".into());
        }
        Ok(())
    }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Outcome {
    pub kind: String,
    pub line: usize,
    pub misses: Vec<Miss>,
}

#[derive(Deserialize, Serialize, Debug, PartialEq, Clone)]
#[serde(deny_unknown_fields)]
pub(super) struct Miss {
    pub from: Value,
    // Keep every field of every reason, including nested differences and
    // the expected step. The checker is authoritative for the variant.
    pub why: Value,
}

impl Report {
    pub(super) fn validate(&self, m: &Manifest, program: &Program) -> Result<()> {
        if self.version != 3
            || self.mode != "trace"
            || self.search != "breadth_first"
            || self.model != m.model
            || !self.unchecked.is_empty()
            || self.outcome.kind != "diverges"
            || self.outcome.line != m.line
            || self.states != m.events
            || self.matched != m.step
            || !(1..=3).contains(&self.outcome.misses.len())
        {
            return Err("report disagrees with terminal divergence".into());
        }
        let lines = self.behavior.iter().filter_map(|step| step.line);
        if !lines.eq(1..=u32::try_from(self.matched)?) {
            return Err("report behavior disagrees with matched prefix".into());
        }
        if self.coverage.stutters != 0 {
            return Err("took-only coverage cannot include stutters".into());
        }
        let steps = spock_engine::trace::step_actions(program);
        for (index, step) in self.behavior.iter().enumerate() {
            step.validate(program, u32::try_from(index + 1)?, &steps)?;
        }
        Ok(())
    }

    pub(super) fn compare(&self, fresh: &Self) -> Result<()> {
        // Only the reported (at most three) predecessors are observable.
        let mut remaining: Vec<_> = fresh.outcome.misses.iter().collect();
        for saved in &self.outcome.misses {
            let i = remaining.iter().position(|miss| *miss == saved).ok_or("changed witness")?;
            remaining.swap_remove(i);
        }
        if !remaining.is_empty() {
            return Err("missing witness".into());
        }
        Ok(())
    }
}
