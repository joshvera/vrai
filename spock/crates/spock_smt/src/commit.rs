//! F0014's commit rule as SMT obligations: after an interface operation, the action must
//! finish. The explicit-state engine checks it at run time on the states it reaches; the SMT
//! backends check it once for the model (see [`spock_ir::commit`]).

use std::borrow::Cow;

use spock_ir::commit::{CommitHazard, HazardKind, Inhabited, commit_hazards};
use spock_ir::{Program, Span};

use crate::encode::EncodeError;

/// That a type an action chooses from after an operation has a value: a condition on the
/// model's constants, to hold before any proof runs.
pub(crate) struct CommitObligation {
    /// The action that chooses.
    pub action: String,
    pub message: String,
    pub smt: String,
    pub span: Span,
}

/// `program` with its operations erased once the commit rule holds with no obligation left:
/// operations are then ordinary actions, and the reductions that leave them alone (SROA)
/// apply. Otherwise `program` itself, and the encoder reports the step or checks the
/// obligations.
pub(crate) fn erase_committed_ops(program: &Program) -> Cow<'_, Program> {
    if program.has_ops() && commit_obligations(program).is_ok_and(|o| o.is_empty()) {
        Cow::Owned(program.without_ops())
    } else {
        Cow::Borrowed(program)
    }
}

/// The obligations that make `program`'s operations safe to treat as ordinary actions, or the
/// error for a step after an operation that may fail whatever the constants are.
pub(crate) fn commit_obligations(program: &Program) -> Result<Vec<CommitObligation>, EncodeError> {
    let mut out: Vec<CommitObligation> = Vec::new();
    for h in commit_hazards(program) {
        let span = program.actions[h.action.index()].span;
        let ty = match h.kind {
            HazardKind::MayFail => {
                return Err(EncodeError::new(
                    format!(
                        "{}; the front end refuses it",
                        describe(program, &h, "may take no step")
                    ),
                    Some(span),
                ));
            }
            HazardKind::TypeChoice(ty) => ty,
        };
        let condition = program.inhabited(ty);
        if condition == Inhabited::Always {
            continue;
        }
        let what = format!("chooses from `{}`, which is empty", program.show(ty));
        let message = describe(program, &h, &what);
        if out.iter().any(|o| o.message == message) {
            continue;
        }
        out.push(CommitObligation {
            action: program.actions[h.action.index()].name.clone(),
            message,
            smt: smt(&condition),
            span,
        });
    }
    Ok(out)
}

fn describe(program: &Program, h: &CommitHazard, what: &str) -> String {
    let after = &program.actions[h.after.index()];
    let did = after
        .op
        .as_ref()
        .map_or_else(|| after.name.clone(), |op| format!("{}.{}", op.interface, op.op));
    format!(
        "{} {what} after {did}: an action that has done an operation must finish (F0014's commit rule)",
        program.actions[h.action.index()].name
    )
}

/// `condition` over the encoder's constants `c_{i}`.
fn smt(condition: &Inhabited) -> String {
    match condition {
        Inhabited::Always => "true".to_owned(),
        Inhabited::Never => "false".to_owned(),
        Inhabited::Range { lo, hi } => format!("(<= c_{} c_{})", lo.0, hi.0),
        Inhabited::All(items) => join("and", items),
        Inhabited::Any(items) => join("or", items),
    }
}

fn join(op: &str, items: &[Inhabited]) -> String {
    let parts: Vec<String> = items.iter().map(smt).collect();
    format!("({op} {})", parts.join(" "))
}
