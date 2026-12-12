use harness::{Applied, DriverError, Input, Target};
use serde::Serialize;
use serde_json::Value;
use std::{env, io, path::Path};

type Result<T> = std::result::Result<T, String>;

#[derive(Serialize)]
struct Frame {
    action: Option<String>,
    args: Value,
    state: Value,
    probes: Vec<Probe>,
}

#[derive(Serialize)]
struct Probe {
    result: ProbeResult,
    state: Value,
}

#[derive(Serialize)]
#[serde(rename_all = "snake_case")]
enum ProbeResult {
    Took,
    Refused,
}

#[derive(Serialize)]
struct Replay {
    domain: Vec<Input>,
    frames: Vec<Frame>,
}

fn capture(mut driver: impl Target, inputs: Vec<Input>, domain: Vec<Input>) -> Result<Replay> {
    if inputs.is_empty() || domain.is_empty() {
        return Err("empty walk or probe domain".into());
    }
    let mut frames = Vec::with_capacity(inputs.len() + 1);
    for input in std::iter::once(None).chain(inputs.into_iter().map(Some)) {
        if let Some(input) = &input {
            let applied = driver.apply(input).map_err(|err| err.to_string())?;
            if !matches!(applied, Applied::Took) {
                return Err(format!("walk input {input:?}: {applied:?}"));
            }
        }
        let state = driver.observe().map_err(|err| err.to_string())?;
        let mut probes = Vec::with_capacity(domain.len());
        for probe in &domain {
            let mut branch = driver.clone();
            let result = match branch.apply(probe).map_err(|err| err.to_string())? {
                Applied::Took => ProbeResult::Took,
                Applied::Refused(_) => ProbeResult::Refused,
                Applied::Unsupported(why) => return Err(format!("probe {probe:?}: {why}")),
            };
            let state = branch.observe().map_err(|err| err.to_string())?;
            probes.push(Probe { result, state });
        }
        let (action, args) = input.map_or_else(
            || (None, Value::Array(Vec::new())),
            |input| (Some(input.action), input.args),
        );
        frames.push(Frame {
            action,
            args,
            state,
            probes,
        });
    }
    Ok(Replay { domain, frames })
}

// Each generated driver has its own Action, State, Applied and DriverError.
macro_rules! adapter {
    ($name:ident, $lib:ident, $driver:ident) => {
        fn $name(spec: &Path, model: &str, steps: Vec<(String, Value)>) -> Result<Replay> {
            use g::{Action, Driver};
            use $lib::{generated as g, $driver};

            #[derive(Clone)]
            struct Clean($driver);

            impl Target for Clean {
                fn apply(&mut self, input: &Input) -> std::result::Result<Applied, DriverError> {
                    let action = Action::from_step(&input.action, &input.args)?;
                    Ok(
                        match g::dispatch(&mut self.0, &action)
                            .map_err(harness::from_generated!(g::DriverError))?
                        {
                            g::Applied::Took => Applied::Took,
                            g::Applied::Refused(why) => Applied::Refused(why),
                            g::Applied::Unsupported(why) => Applied::Unsupported(why),
                        },
                    )
                }

                fn observe(&self) -> std::result::Result<Value, DriverError> {
                    let state = self
                        .0
                        .observe()
                        .map_err(harness::from_generated!(g::DriverError))?;
                    serde_json::to_value(state).map_err(|err| DriverError::Broken(err.to_string()))
                }
            }

            let init = serde_json::from_value(harness::init(spec, model)?)
                .map_err(|err| err.to_string())?;
            let driver = Clean($driver::init(&init).map_err(|err| err.to_string())?);
            let input = |action: Action| Input {
                action: action.name().into(),
                args: action.args(),
            };
            let inputs = steps
                .iter()
                .map(|(name, args)| Action::from_step(name, args).map(input))
                .collect::<Result<Vec<_>>>()?;
            capture(
                driver,
                inputs,
                Action::all().into_iter().map(input).collect(),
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
        return Err("walk-replay-dw requires --experimental".into());
    }
    let drive = match (target.as_str(), model.as_str()) {
        ("paxos", "three_ballots") => paxos,
        ("two_phase", "three_rms") => two_phase,
        ("kvs", "small") => kvs,
        _ => return Err("unknown target/model".into()),
    };
    let spec = format!("specs/{target}/{target}.spock");
    let inputs = serde_json::from_reader(io::stdin().lock()).map_err(|err| err.to_string())?;
    let replay = drive(Path::new(&spec), model, inputs)?;
    serde_json::to_writer(io::stdout().lock(), &replay).map_err(|err| err.to_string())
}
