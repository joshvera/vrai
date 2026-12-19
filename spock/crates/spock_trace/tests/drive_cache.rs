//! Drives a write-behind cache in process (F0022), whose write-backs are steps of its own that
//! no test gives and nothing logs. Two ways to drive them: the model hides them, and the run
//! matches whatever the cache did between two observations (`background`); or the adapter
//! exposes a `flush` hook, and the model picks when it happens (`hook`).

#[path = "drive/cache_background.rs"]
#[rustfmt::skip]
mod background;
#[path = "drive/cache_hook.rs"]
#[rustfmt::skip]
mod hook;
#[path = "drive/cache_store.rs"]
mod store;

use serde_json::json;
use spock_trace::drive::{
    Adapter, Applied, Drive, DriveReport, DriverError, Failed, Failure, Input, Value,
};
use store::{Cache, Fault};

const SPEC: &str = "tests/drive/cache.spock";

/// The observation both models share: what is on disk and what is held back, per key.
macro_rules! observe {
    ($m:ident, $cache:expr) => {{
        use $m::{Key, Map, SpockOption, Val};
        let keys = [Key::A, Key::B, Key::C];
        let read = |f: &dyn Fn(&Key) -> Option<Val>| -> Map<Key, SpockOption<Val>> {
            keys.iter().map(|k| (k.clone(), f(k).into())).collect()
        };
        Ok($m::Observation {
            durable: Some(read(&|k| $cache.on_disk(k).cloned())),
            pending: Some(read(&|k| $cache.held(k).cloned())),
        })
    }};
}

/// The cache writes back on its own; the model's `write_back` is hidden.
struct OnItsOwn(Cache<background::Key, background::Val>);

impl background::Driver for OnItsOwn {
    fn init(_: &background::State) -> Result<Self, background::DriverError> {
        Ok(OnItsOwn(Cache::write_behind(2)))
    }

    fn put(
        &mut self,
        k: background::Key,
        v: background::Val,
    ) -> Result<background::Applied, background::DriverError> {
        self.0.put(k, v);
        Ok(background::Applied::Took)
    }

    fn observe(&self) -> Result<background::Observation, background::DriverError> {
        observe!(background, self.0)
    }
}

/// The cache writes back only when the test calls `flush`.
struct OnRequest(Cache<hook::Key, hook::Val>);

impl hook::Driver for OnRequest {
    fn init(_: &hook::State) -> Result<Self, hook::DriverError> {
        Ok(OnRequest(Cache::on_flush()))
    }

    fn put(&mut self, k: hook::Key, v: hook::Val) -> Result<hook::Applied, hook::DriverError> {
        self.0.put(k, v);
        Ok(hook::Applied::Took)
    }

    fn flush(&mut self) -> Result<hook::Applied, hook::DriverError> {
        self.0.flush();
        Ok(hook::Applied::Took)
    }

    fn observe(&self) -> Result<hook::Observation, hook::DriverError> {
        observe!(hook, self.0)
    }
}

spock_trace::adapter!(Background, OnItsOwn, background);
spock_trace::adapter!(Hook, OnRequest, hook);

fn background(fault: Option<Fault>) -> Result<DriveReport, Box<Failed>> {
    Drive::new(SPEC, Some("background")).seeds(0..100).steps(20).run(|| {
        let mut cache = Cache::write_behind(2);
        cache.fault = fault;
        Ok(Background(OnItsOwn(cache)))
    })
}

fn hook(fault: Option<Fault>) -> Result<DriveReport, Box<Failed>> {
    Drive::new(SPEC, Some("hook")).seeds(0..100).steps(20).run(|| {
        let mut cache = Cache::on_flush();
        cache.fault = fault;
        Ok(Hook(OnRequest(cache)))
    })
}

#[test]
fn write_backs_on_its_own_match_hidden_steps() {
    let driven = background(None).unwrap_or_else(|f| panic!("{f}"));
    eprintln!("{driven:?}");
    assert_eq!(driven.seeds_run, 100);
    assert!(driven.taken.contains_key("State::put"));
}

#[test]
fn a_write_back_that_loses_the_value_diverges() {
    let failed = background(Some(Fault::WriteBackLoses)).expect_err("the fault is caught");
    eprintln!("{failed}");
    assert_eq!(failed.failure, Failure::Conformance);
}

#[test]
fn write_backs_on_flush_match_the_hook() {
    let driven = hook(None).unwrap_or_else(|f| panic!("{f}"));
    eprintln!("{driven:?}");
    assert!(driven.taken.contains_key("State::flush"));
}

#[test]
fn a_flush_that_skips_a_key_diverges() {
    let failed = hook(Some(Fault::FlushSkipsLast)).expect_err("the fault is caught");
    eprintln!("{failed}");
    assert_eq!(failed.failure, Failure::Conformance);
    assert_eq!(failed.inputs.last().map(|i| i.action.as_str()), Some("State::flush"));
}

/// A cache whose listeners see a put publish every held-back write to disk, which the put
/// then takes back: each state is a state of the model (a flush, then the put from before
/// it), but the run can't go from the first to the second, as durable writes stay durable.
struct Retracts {
    hook: Hook,
    seen: Vec<Value>,
}

impl Adapter for Retracts {
    fn inputs(&self) -> Vec<Input> {
        self.hook.inputs()
    }

    fn apply(&mut self, input: &Input) -> Result<Applied, DriverError> {
        if input.action == "State::put" {
            // What a listener sees mid-call: every held-back key on disk, none held back.
            let mut published = self.hook.observe()?;
            let pending = published["pending"].clone();
            for (k, entry) in pending.as_array().into_iter().flatten().enumerate() {
                if entry[1] != json!("None") {
                    published["durable"][k][1] = entry[1].clone();
                }
                published["pending"][k][1] = json!("None");
            }
            self.seen.push(published);
        }
        self.hook.apply(input)
    }

    fn observe(&self) -> Result<Value, DriverError> {
        self.hook.observe()
    }

    fn saw(&mut self) -> Result<Vec<Value>, DriverError> {
        Ok(std::mem::take(&mut self.seen))
    }
}

/// Each state seen during a call is a state some behavior passes through, and so is the state
/// after it: the run fails because the second doesn't follow from the first.
#[test]
fn a_state_after_the_call_that_does_not_follow_from_those_seen_during_it_fails() {
    let failed = Drive::new(SPEC, Some("hook"))
        .seeds(0..100)
        .steps(20)
        .run(|| Ok(Retracts { hook: Hook(OnRequest(Cache::on_flush())), seen: Vec::new() }))
        .expect_err("the retraction is caught");
    eprintln!("{failed}");
    assert_eq!(failed.failure, Failure::Conformance);
    assert!(failed.message.contains("doesn't follow from those seen during"), "{failed}");
}

/// Same cache, same inputs, different enumeration order. Record actual calls,
/// since a successful DriveReport only counts actions, not their arguments.
struct Reordered<'a> {
    cache: Hook,
    calls: &'a std::cell::RefCell<Vec<Input>>,
}

impl Adapter for Reordered<'_> {
    fn inputs(&self) -> Vec<Input> {
        let mut inputs = self.cache.inputs();
        inputs.rotate_left(1);
        inputs
    }

    fn apply(&mut self, input: &Input) -> Result<Applied, DriverError> {
        self.calls.borrow_mut().push(input.clone());
        self.cache.apply(input)
    }

    fn observe(&self) -> Result<Value, DriverError> {
        self.cache.observe()
    }
}

fn original_failure() -> Box<Failed> {
    let original = Drive::new(SPEC, Some("hook"))
        .seeds(0..10)
        .steps(12)
        .run(|| {
            let mut cache = Cache::on_flush();
            cache.fault = Some(Fault::FlushSkipsLast);
            Ok(Hook(OnRequest(cache)))
        })
        .expect_err("the original cache misses a flush");
    assert_eq!(original.failure, Failure::Conformance);
    assert_eq!(original.inputs.last().unwrap().action, "State::flush");

    original
}

#[test]
fn regenerating_a_seed_can_pass_without_replaying_the_failed_inputs() {
    let original = original_failure();
    let calls = std::cell::RefCell::default();
    let regenerated = Drive::new(SPEC, Some("hook"))
        .seeds(original.seed..original.seed + 1)
        .steps(original.step)
        .run(|| Ok(Reordered { cache: Hook(OnRequest(Cache::on_flush())), calls: &calls }))
        .expect("the corrected cache conforms");
    assert_eq!(regenerated.steps, original.inputs.len() as u64);
    let actual = calls.into_inner();
    assert_eq!(actual.len(), original.inputs.len());
    assert_ne!(actual[0], original.inputs[0]);
    eprintln!(
        "seed {}, {} calls, first input differs: recorded {}, regenerated {}",
        original.seed, original.step, original.inputs[0], actual[0]
    );
}

#[test]
fn recorded_order_reproduces_the_flush_and_checks_every_call_on_the_fix() {
    let original = original_failure();
    let drive = Drive::new(SPEC, Some("hook")).steps(original.step);
    for fault in [Some(Fault::FlushSkipsLast), None] {
        let calls = std::cell::RefCell::default();
        let result = drive.experimental_run_recorded(original.seed, &original.inputs, || {
            let mut cache = Cache::on_flush();
            cache.fault = fault;
            Ok(Reordered { cache: Hook(OnRequest(cache)), calls: &calls })
        });
        assert_eq!(calls.into_inner(), original.inputs);
        if fault.is_some() {
            let failed = result.expect_err("replay must reach the original bad flush");
            assert_eq!(failed.failure, Failure::Conformance);
            assert_eq!(failed.seed, original.seed);
            assert_eq!(failed.step, original.step);
            assert_eq!(failed.trace, original.trace);
        } else {
            let report = result.expect("all recorded calls conform on the fixed cache");
            assert_eq!(report.seeds_run, 1);
            assert_eq!(report.steps, original.inputs.len() as u64);
        }
    }
}

#[test]
fn recorded_order_requires_the_full_count_even_when_the_prefix_matches() {
    let original = original_failure();
    let short = &original.inputs[..original.inputs.len() - 1];
    let failed = Drive::new(SPEC, Some("hook"))
        .steps(original.step)
        .experimental_run_recorded(original.seed, short, || -> Result<Hook, DriverError> {
            panic!("a truncated schedule should never start the adapter")
        })
        .unwrap_err();
    assert!(matches!(failed.failure, Failure::Runtime(_)));
    assert_eq!(failed.step, 0);
}

#[test]
fn recorded_order_requires_exact_arguments_without_resampling() {
    let calls = std::cell::RefCell::default();
    let missing = Input { action: "State::put".into(), args: json!(["c", "unknown"]) };
    let failed = Drive::new(SPEC, Some("hook"))
        .steps(1)
        .experimental_run_recorded(17, &[missing], || {
            Ok(Reordered { cache: Hook(OnRequest(Cache::on_flush())), calls: &calls })
        })
        .unwrap_err();
    assert!(matches!(failed.failure, Failure::Runtime(_)));
    assert_eq!(failed.step, 1);
    assert!(calls.into_inner().is_empty());
}

#[test]
fn recorded_order_keeps_repeated_calls_even_under_a_seed_override() {
    let put = hook::Action::Put { k: hook::Key::C, v: hook::Val::X };
    let inputs = [put.clone(), put, hook::Action::Flush]
        .map(|a| Input { action: a.name().into(), args: a.args() });
    let calls = std::cell::RefCell::default();
    let report = Drive::new(SPEC, Some("hook"))
        .steps(3)
        .experimental_run_recorded(17, &inputs, || {
            Ok(Reordered { cache: Hook(OnRequest(Cache::on_flush())), calls: &calls })
        })
        .unwrap();
    assert_eq!(report.steps, 3);
    assert_eq!(calls.into_inner(), inputs);
}

#[test]
fn recorded_order_rejects_in_call_observations() {
    let put = hook::Action::Put { k: hook::Key::C, v: hook::Val::X };
    let input = Input { action: put.name().into(), args: put.args() };
    let failed = Drive::new(SPEC, Some("hook"))
        .steps(1)
        .experimental_run_recorded(17, &[input], || {
            Ok(Retracts { hook: Hook(OnRequest(Cache::on_flush())), seen: Vec::new() })
        })
        .unwrap_err();
    assert!(matches!(failed.failure, Failure::Runtime(_)));
    assert_eq!(failed.step, 1);
}

#[test]
fn an_unsupported_last_call_cannot_turn_a_prefix_into_a_pass() {
    struct NoFlush(Hook);
    impl Adapter for NoFlush {
        fn inputs(&self) -> Vec<Input> {
            self.0.inputs()
        }

        fn apply(&mut self, input: &Input) -> Result<Applied, DriverError> {
            if input.action == "State::flush" {
                return Ok(Applied::Unsupported("flush unavailable".into()));
            }
            self.0.apply(input)
        }

        fn observe(&self) -> Result<Value, DriverError> {
            self.0.observe()
        }
    }
    let inputs = [hook::Action::Put { k: hook::Key::C, v: hook::Val::X }, hook::Action::Flush]
        .map(|a| Input { action: a.name().into(), args: a.args() });
    let failed = Drive::new(SPEC, Some("hook"))
        .steps(2)
        .experimental_run_recorded(17, &inputs, || Ok(NoFlush(Hook(OnRequest(Cache::on_flush())))))
        .unwrap_err();
    assert!(matches!(failed.failure, Failure::Runtime(_)));
    assert_eq!(failed.step, 2);
    assert_eq!(failed.inputs, inputs);
}

/// #562: the original failure, saved as a recording and read back, reproduces on the faulty
/// cache, passes on the fixed one, and an adapter that breaks instead is neither.
#[test]
fn a_saved_recording_reproduces_passes_on_the_fix_and_never_counts_a_broken_adapter() {
    use spock_trace::recording::{Build, Origin, Recording, Replaying, Verdict};
    let build = || Build { adapter: "cache test".into(), source: "store".into() };
    let under = Replaying { spec: SPEC, model: Some("hook"), build: build(), sources: &["store"] };
    let original = original_failure();
    let saved = Recording::of(
        SPEC,
        Some("hook"),
        build(),
        Origin::Sampled { seed: original.seed },
        &original,
    )
    .unwrap()
    .to_json()
    .unwrap();
    let recording = Recording::from_json(&saved).unwrap();
    assert_eq!(recording.inputs(), original.inputs.as_slice());

    let faulty = recording.replay(&under, || {
        let mut cache = Cache::on_flush();
        cache.fault = Some(Fault::FlushSkipsLast);
        Ok(Hook(OnRequest(cache)))
    });
    assert_eq!(faulty, Ok(Verdict::Reproduced));

    let fixed = recording.replay(&under, || Ok(Hook(OnRequest(Cache::on_flush())))).unwrap();
    assert_eq!(fixed, Verdict::Passed { steps: original.inputs.len() as u64 });

    struct BreaksOnFlush(Hook);
    impl Adapter for BreaksOnFlush {
        fn inputs(&self) -> Vec<Input> {
            self.0.inputs()
        }

        fn apply(&mut self, input: &Input) -> Result<Applied, DriverError> {
            if input.action == "State::flush" {
                return Err(DriverError::Broken("the adapter lost its flush".into()));
            }
            self.0.apply(input)
        }

        fn observe(&self) -> Result<Value, DriverError> {
            self.0.observe()
        }
    }
    let broken =
        recording.replay(&under, || Ok(BreaksOnFlush(Hook(OnRequest(Cache::on_flush()))))).unwrap();
    let Verdict::Differs { got, .. } = broken else { panic!("{broken:?}") };
    assert!(matches!(got.failure, Failure::Runtime(DriverError::Broken(_))), "{got:?}");
    assert_eq!(got.step, original.step);
}
