// Built inside a private export of the pinned testbed.
use harness::{Applied, DriverError, Input, Run, Target, Verdict, Witness};
use serde_json::Value;
use std::{collections::HashSet, env, io, path::Path};

type Result<T> = std::result::Result<T, String>;

fn replay(
    mut target: impl Target,
    inputs: Vec<Input>,
    probes: Vec<Input>,
    spec: &Path,
    model: &str,
) -> Result<()> {
    if inputs.is_empty() || probes.is_empty() {
        return Err("empty witness or probe domain".into());
    }
    // Capture the main path separately so speculative copies never enter the trace.
    let fresh = target.clone();
    let mut run = Run::new(&target.observe().map_err(|e| e.to_string())?);
    for input in &inputs {
        match target.apply(input).map_err(|e| e.to_string())? {
            Applied::Took => run.step(input, &target.observe().map_err(|e| e.to_string())?),
            other => return Err(format!("{input:?}: {other:?}")),
        }
    }
    let witness = Witness {
        action: "S60".into(),
        inputs,
        probe: None,
    };
    let mut seen = HashSet::new();
    let verdict = harness::replay(spec, model, fresh, &witness, &probes, true, &mut seen)
        .map_err(|e| e.to_string())?;
    if !matches!(verdict, Verdict::Pass) || harness::unsupported() != 0 || seen.is_empty() {
        return Err(format!(
            "strict replay: {verdict}, unsupported={}",
            harness::unsupported()
        ));
    }
    eprintln!(
        "{model}: {} probes, {} state/input checks",
        probes.len(),
        seen.len()
    );
    print!("{}", run.jsonl());
    Ok(())
}

// Each generated module defines its own Driver, Applied and DriverError.
macro_rules! adapter {
    ($name:ident, $lib:ident, $driver:ident) => {
        fn $name(spec: &Path, model: &str, steps: Vec<(String, Value)>) -> Result<()> {
            use g::{Action, Driver};
            use $lib::{generated as g, $driver};
            #[derive(Clone)]
            struct Clean($driver);
            impl Target for Clean {
                fn apply(&mut self, input: &Input) -> std::result::Result<Applied, DriverError> {
                    let action = Action::from_step(&input.action, &input.args)?;
                    match g::dispatch(&mut self.0, &action)
                        .map_err(harness::from_generated!(g::DriverError))?
                    {
                        g::Applied::Took => Ok(Applied::Took),
                        g::Applied::Refused(why) => Ok(Applied::Refused(why)),
                        g::Applied::Unsupported(why) => Err(DriverError::Broken(why)),
                    }
                }
                fn observe(&self) -> std::result::Result<Value, DriverError> {
                    let state = self
                        .0
                        .observe()
                        .map_err(harness::from_generated!(g::DriverError))?;
                    serde_json::to_value(state).map_err(|e| DriverError::Broken(e.to_string()))
                }
            }
            let init =
                serde_json::from_value(harness::init(spec, model)?).map_err(|e| e.to_string())?;
            let target = Clean($driver::init(&init).map_err(|e| e.to_string())?);
            let input = |a: Action| Input {
                action: a.name().into(),
                args: a.args(),
            };
            let inputs = steps
                .iter()
                .map(|(name, args)| Action::from_step(name, args).map(input))
                .collect::<Result<Vec<_>>>()?;
            replay(
                target,
                inputs,
                Action::all().into_iter().map(input).collect(),
                spec,
                model,
            )
        }
    };
}

adapter!(paxos, paxos_driver, Paxos);
adapter!(two_phase, two_phase_driver, TwoPhase);
adapter!(kvs, kvs_driver, Kvs);

fn main() -> Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    let [flag, target, model] = args.as_slice() else {
        return Err("expected --experimental TARGET MODEL".into());
    };
    if flag != "--experimental" {
        return Err("experimental replay requires --experimental".into());
    }
    let drive = match target.as_str() {
        "paxos" => paxos,
        "two_phase" => two_phase,
        "kvs" => kvs,
        _ => return Err("unknown driver".into()),
    };
    let spec = format!("specs/{target}/{target}.spock");
    drive(
        Path::new(&spec),
        model,
        serde_json::from_reader(io::stdin()).map_err(|e| e.to_string())?,
    )
}
