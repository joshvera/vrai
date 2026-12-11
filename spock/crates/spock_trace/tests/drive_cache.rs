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

use spock_trace::drive::{Drive, DriveReport, Failed, Failure};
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
