//! F0026 step 1. Separate, bounded admission evidence. No state search,
//! instrumentation, postcondition checking or change to the program.
use crate::{LoadMode, SPEC_ERROR, load_mode, suite::SuiteArgs};
use spock_ir::{
    BinOp, Builtin, Expr, ExprKind as K, UnOp, Value,
    bitvec::{BitVec, BitVecType, BvOp, IntWidth, Signedness},
};
use std::process::ExitCode;

const EVAL_DEPTH: u8 = 128;
const BYTE: BitVecType = BitVecType { signedness: Signedness::Unsigned, width: IntWidth::W8 };

pub(crate) fn check(args: SuiteArgs, limit: u16) -> ExitCode {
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
            .and_then(|e| eval(&constants, e, None, EVAL_DEPTH));
        match value {
            Ok(v) => constants.push(v),
            Err(error) => {
                eprint!("cannot initialize constant {}: ", c.name);
                match error {
                    Failure::Undefined(span) => {
                        eprintln!("undefined operation at {}-{}", span.lo, span.hi)
                    }
                    Failure::Unsupported => eprintln!("unsupported expression"),
                }
                return ExitCode::from(SPEC_ERROR);
            }
        }
    }
    for id in &program.model.assumptions {
        let f = &program.fns[id.index()];
        if eval(&constants, &f.body, None, EVAL_DEPTH) != Ok(Value::Bool(true)) {
            eprintln!("cannot establish model assumption {}", f.name);
            return ExitCode::from(SPEC_ERROR);
        }
    }
    let mut exit = 0;
    for request in requests {
        let subject = &program.fns[request.subject.index()];
        let admission = &program.fns[request.admission.index()];
        let promise = &program.fns[request.promise.index()];
        let name = format!(
            "{} ({}, {}, {})",
            program.model.name, subject.name, admission.name, promise.name
        );
        let mut admitted = 0;
        let mut witness = None;
        let mut checked = 0;
        for x in (u8::MIN..=u8::MAX).take(usize::from(limit)) {
            let Ok(byte) = BitVec::from_int(BYTE, i128::from(x)) else {
                return ExitCode::from(SPEC_ERROR);
            };
            match eval(&constants, &admission.body, Some(byte), EVAL_DEPTH) {
                Ok(Value::Bool(true)) => {
                    admitted += 1;
                    witness.get_or_insert(x);
                }
                Ok(Value::Bool(false)) => {}
                Err(Failure::Undefined(span)) => {
                    println!("{name} evaluation error input={x}");
                    eprintln!(
                        "undefined operation at {}:{}-{}",
                        program.files.get(span.file as usize).map_or(spec, String::as_str),
                        span.lo,
                        span.hi
                    );
                    exit = SPEC_ERROR;
                    break;
                }
                _ => {
                    println!("{name} unsupported input={x}");
                    exit = SPEC_ERROR;
                    break;
                }
            }
            checked += 1;
        }
        if checked != limit {
            continue;
        }
        let status = if checked < 256 {
            exit = exit.max(20);
            "unknown"
        } else if witness.is_none() {
            exit = exit.max(1);
            "empty"
        } else {
            "feasible"
        };
        let witness = witness.map_or_else(|| "none".to_owned(), |x| x.to_string());
        println!("{name} {status} checked={checked} admitted={admitted} witness={witness}");
    }
    ExitCode::from(exit)
}

#[derive(PartialEq)]
enum Failure {
    Undefined(spock_ir::Span),
    Unsupported,
}

// The pilot evaluates only the checked scalar fragment shared with Surface.
// Short-circuit before descending. Anything outside it fails closed.
fn eval(constants: &[Value], e: &Expr, input: Option<BitVec>, depth: u8) -> Result<Value, Failure> {
    use Failure::{Undefined, Unsupported};
    let depth = depth.checked_sub(1).ok_or(Unsupported)?;
    let sub = |arg| eval(constants, arg, input, depth);
    match &e.kind {
        K::Bool(b) => Ok(Value::Bool(*b)),
        K::BitVec(v) if v.ty() == BYTE => Ok(Value::BitVec(*v)),
        K::Local(id) if id.index() == 0 => input.map(Value::BitVec).ok_or(Unsupported),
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
            result.map(Value::BitVec).map_err(|_| Undefined(e.span))
        }
        _ => Err(Unsupported),
    }
}
