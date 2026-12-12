//! F0026 experimental admission and provider enumeration. No state search,
//! caller instrumentation or reusable summaries.
use crate::{LoadMode, SPEC_ERROR, load_mode, suite::SuiteArgs};
use spock_ir::{
    BinOp, Builtin, Expr, ExprKind as K, UnOp, Value,
    bitvec::{BitVec, BitVecError, BitVecType, BvOp, IntWidth, Signedness},
};
use std::process::ExitCode;

const EVAL_DEPTH: u8 = 128;
const BYTE: BitVecType = BitVecType { signedness: Signedness::Unsigned, width: IntWidth::W8 };

// Declaration order sets the priority across requests, independently of CLI codes.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Verdict {
    Success,
    Incomplete,
    Failed,
    SpecError,
}

impl Verdict {
    fn exit_code(self) -> ExitCode {
        match self {
            Self::Success => ExitCode::SUCCESS,
            Self::Incomplete => ExitCode::from(20),
            Self::Failed => ExitCode::FAILURE,
            Self::SpecError => ExitCode::from(SPEC_ERROR),
        }
    }
}

pub(crate) fn check(args: SuiteArgs, limit: u16, provider: bool) -> ExitCode {
    let [path] = args.paths.as_slice() else {
        eprintln!("contract feasibility checks one model of one file");
        return ExitCode::from(SPEC_ERROR);
    };
    let Some(spec) = path.to_str() else {
        eprintln!("spock check: the path isn't UTF-8");
        return ExitCode::from(SPEC_ERROR);
    };
    let (_, program, requests) = match load_mode(
        spec,
        args.model.as_deref(),
        args.root.as_deref(),
        LoadMode::ContractFeasibility,
    ) {
        Ok(loaded) => loaded,
        Err(error) => {
            eprint!("{}", error.text);
            return ExitCode::from(SPEC_ERROR);
        }
    };
    if requests.is_empty() {
        eprintln!("model has no contracts");
        return ExitCode::from(SPEC_ERROR);
    }
    // Lowering orders and renumbers constants so each initializer reads only
    // earlier values. Even an unused constant must be defined (F0019 §9).
    let mut constants = Vec::with_capacity(program.consts.len());
    for c in &program.consts {
        let value = c
            .value
            .as_ref()
            .ok_or(Failure::Unsupported)
            .and_then(|e| eval(&constants, e, &[], EVAL_DEPTH));
        match value {
            Ok(v) => constants.push(v),
            Err(error) => {
                eprint!("cannot initialize constant {}: ", c.name);
                match error {
                    Failure::Undefined(span, _) => {
                        eprintln!("undefined operation at {}-{}", span.lo, span.hi)
                    }
                    Failure::Unsupported => eprintln!("unsupported expression"),
                }
                return ExitCode::from(SPEC_ERROR);
            }
        }
    }
    for id in &program.model.assumptions {
        let Some(f) = program.fns.get(id.index()) else {
            eprintln!("unresolved model assumption");
            return ExitCode::from(SPEC_ERROR);
        };
        if eval(&constants, &f.body, &[], EVAL_DEPTH) != Ok(Value::Bool(true)) {
            eprintln!("cannot establish model assumption {}", f.name);
            return ExitCode::from(SPEC_ERROR);
        }
    }
    let site = |span: spock_ir::Span| {
        let file = program.files.get(span.file as usize).map_or(spec, String::as_str);
        format!("{file}:{}-{}", span.lo, span.hi)
    };
    let mut verdict = Verdict::Success;
    for request in requests {
        let [Some(subject), Some(admission), Some(promise)] =
            [request.subject, request.admission, request.promise]
                .map(|id| program.fns.get(id.index()))
        else {
            eprintln!("unresolved contract function");
            return ExitCode::from(SPEC_ERROR);
        };
        let name = format!(
            "{} ({}, {}, {})",
            program.model.name, subject.name, admission.name, promise.name
        );
        let bodies = provider.then_some((&subject.body, &promise.body));
        let mut admitted = 0;
        let mut returns = 0;
        let mut witness = None;
        let mut checked = 0;
        for x in (u8::MIN..=u8::MAX).take(usize::from(limit)) {
            let Ok(byte) = BitVec::from_int(BYTE, i128::from(x)) else {
                return ExitCode::from(SPEC_ERROR);
            };
            match check_input(&constants, Value::BitVec(byte), &admission.body, bodies) {
                Ok(Outcome::Excluded) => {}
                Ok(outcome @ (Outcome::Admitted | Outcome::Returned)) => {
                    admitted += 1;
                    witness.get_or_insert(x);
                    if matches!(outcome, Outcome::Returned) {
                        returns += 1;
                    }
                }
                Ok(Outcome::Violation(result)) => {
                    println!(
                        "{name} postcondition failed input={x} result={}",
                        result.show(&program)
                    );
                    eprintln!("postcondition at {}", site(promise.body.span));
                    verdict = verdict.max(Verdict::Failed);
                    break;
                }
                Err((clause, failure)) => {
                    let detail = if provider { format!(" clause={clause}") } else { String::new() };
                    match failure {
                        Failure::Undefined(span, reason) => {
                            let cause =
                                if provider { format!(": {reason}") } else { String::new() };
                            println!("{name} evaluation error input={x}{detail}{cause}");
                            eprintln!("undefined operation at {}", site(span));
                        }
                        Failure::Unsupported => println!("{name} unsupported input={x}{detail}"),
                    }
                    verdict = Verdict::SpecError;
                    break;
                }
            }
            checked += 1;
        }
        if checked != limit {
            continue;
        }
        let status = if checked < 256 {
            verdict = verdict.max(Verdict::Incomplete);
            "unknown"
        } else if witness.is_none() {
            verdict = verdict.max(Verdict::Failed);
            "empty"
        } else if provider {
            "enumerated"
        } else {
            "feasible"
        };
        let witness = witness.map_or_else(|| "none".to_owned(), |x| x.to_string());
        let evidence = if provider { format!(" returns={returns}") } else { String::new() };
        println!(
            "{name} {status} checked={checked} admitted={admitted} witness={witness}{evidence}"
        );
    }
    verdict.exit_code()
}

enum Outcome {
    Excluded,
    Admitted,
    Returned,
    Violation(Value),
}

fn check_input(
    constants: &[Value],
    input: Value,
    admission: &Expr,
    provider: Option<(&Expr, &Expr)>,
) -> Result<Outcome, (&'static str, Failure)> {
    let args = std::slice::from_ref(&input);
    match eval(constants, admission, args, EVAL_DEPTH).map_err(|e| ("admission", e))? {
        Value::Bool(false) => return Ok(Outcome::Excluded),
        Value::Bool(true) => {}
        _ => return Err(("admission", Failure::Unsupported)),
    }
    let Some((body, promise)) = provider else { return Ok(Outcome::Admitted) };
    let result = eval(constants, body, args, EVAL_DEPTH).map_err(|e| ("body", e))?;
    let args = [input, result];
    match eval(constants, promise, &args, EVAL_DEPTH).map_err(|e| ("postcondition", e))? {
        Value::Bool(true) => Ok(Outcome::Returned),
        Value::Bool(false) => {
            let [_, result] = args;
            Ok(Outcome::Violation(result))
        }
        _ => Err(("postcondition", Failure::Unsupported)),
    }
}

#[derive(PartialEq)]
enum Failure {
    Undefined(spock_ir::Span, BitVecError),
    Unsupported,
}

// The pilot evaluates only the checked scalar fragment shared with Surface.
// Short-circuit before descending. Anything outside it fails closed.
fn eval(constants: &[Value], e: &Expr, args: &[Value], depth: u8) -> Result<Value, Failure> {
    use Failure::{Undefined, Unsupported};
    let depth = depth.checked_sub(1).ok_or(Unsupported)?;
    let sub = |arg| eval(constants, arg, args, depth);
    match &e.kind {
        K::Bool(b) => Ok(Value::Bool(*b)),
        K::BitVec(v) if v.ty() == BYTE => Ok(Value::BitVec(*v)),
        K::Local(id) => args.get(id.index()).cloned().ok_or(Unsupported),
        K::Const(id) => constants.get(id.index()).cloned().ok_or(Unsupported),
        K::Unary(UnOp::Not, a) => match sub(a)? {
            Value::Bool(v) => Ok(Value::Bool(!v)),
            _ => Err(Unsupported),
        },
        K::If { cond, then, otherwise } => match sub(cond)? {
            Value::Bool(v) => sub(if v { then } else { otherwise }),
            _ => Err(Unsupported),
        },
        K::Binary(op, a, b) => {
            let left = sub(a)?;
            match (op, &left) {
                (BinOp::Eq, _) => Ok(Value::Bool(left == sub(b)?)),
                (BinOp::Ne, _) => Ok(Value::Bool(left != sub(b)?)),
                (BinOp::And, Value::Bool(false)) => Ok(Value::Bool(false)),
                (BinOp::Or, Value::Bool(true)) | (BinOp::Implies, Value::Bool(false)) => {
                    Ok(Value::Bool(true))
                }
                (BinOp::And | BinOp::Or | BinOp::Implies, _) => sub(b),
                _ => Err(Unsupported),
            }
        }
        K::Builtin(Builtin::BitVec(op), args) => {
            let [a, b] = args.as_slice() else { return Err(Unsupported) };
            let (Value::BitVec(l), Value::BitVec(r)) = (sub(a)?, sub(b)?) else {
                return Err(Unsupported);
            };
            let result = match op {
                BvOp::Lt => return Ok(Value::Bool(l < r)),
                BvOp::Le => return Ok(Value::Bool(l <= r)),
                BvOp::Gt => return Ok(Value::Bool(l > r)),
                BvOp::Ge => return Ok(Value::Bool(l >= r)),
                BvOp::Arith(op, mode) => l.arith(*op, *mode, r),
                BvOp::DivRem(op) => l.div_rem(*op, r),
                _ => return Err(Unsupported),
            };
            result.map(Value::BitVec).map_err(|reason| Undefined(e.span, reason))
        }
        _ => Err(Unsupported),
    }
}
