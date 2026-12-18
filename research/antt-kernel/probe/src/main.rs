//! Probe: check one AnTT surface file in-process, as a Rust host (e.g. spock) would, over a cache.
use antt_elab::session::{self, Cache, CheckOptions};
use antt_terms::native::{NativeRegistry, NativeSet};
use std::path::PathBuf;

fn main() {
    let path = PathBuf::from(std::env::args().nth(1).expect("usage: antt-probe FILE.antt CACHE_DIR"));
    let cache = PathBuf::from(std::env::args().nth(2).expect("usage: antt-probe FILE.antt CACHE_DIR"));
    let src = std::fs::read_to_string(&path).expect("read");
    let t = std::time::Instant::now();
    let worker = std::thread::Builder::new()
        .stack_size(antt_terms::STACK_BYTES)
        .spawn(move || {
            let stack = antt_terms::StackBudget::at_thread_entry(antt_terms::STACK_BYTES);
            let mut opts = CheckOptions::on(stack);
            opts.limits.max_steps = 10_000_000_000_000;
            let project = antt_elab::project::Project::locate(&path).ok().flatten();
            let host = NativeSet::none_of(NativeRegistry::new(antt_native::ALL));
            opts.natives = session::natives_of(host, project.as_ref()).expect("natives");
            opts.cache = Some(Cache { dir: cache, threads: 3 });
            let checked = session::try_check_path(&path, &src, opts).expect("session refused");
            let verdict = format!("{:?}", checked.verdict());
            // The translated base rests on the axioms that its project file allows (lem, eps), so
            // `AcceptedWithAxioms` is the pass; `Checked::accepted` is true only with no axiom at all.
            (verdict == "Accepted" || verdict == "AcceptedWithAxioms", verdict)
        })
        .unwrap();
    let (ok, verdict) = worker.join().unwrap();
    println!("accepted={ok} verdict={verdict} wall={:.3}s", t.elapsed().as_secs_f64());
    std::process::exit(if ok { 0 } else { 1 });
}
