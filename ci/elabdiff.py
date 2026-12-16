#!/usr/bin/env python3
"""M5: `.spock` files through the typed translator (formal/Pipeline/Pipeline/Surface/Tr),
tested against spock's own IR.

usage: elabdiff.py graphs  GRAPHS_JSONL... SRC_DIR
       elabdiff.py geng    PIPELINE GRAPHS_JSONL GENG_DIR [--check]
       elabdiff.py census  PIPELINE SRC_DIR WORK [--spock DIR]
       elabdiff.py diff    PIPELINE SRC_DIR IR_DIR WORK [--max-states N] [--samples K]
                           [--timeout S] [--only SUBSTR] [--allow FILE] [--spock DIR]
                           [--refused LEDGER [--update-refusals]] [--jobs J] [--slow FILE]
       elabdiff.py mutants PIPELINE GRAPH_DUMP IR_DUMP SPECS_DIR IR_DIR WORK [--samples K] [--jobs J]
       elabdiff.py refines PIPELINE SRC_DIR IR_DIR SPOCK_DIR EXPECTED [--max-states N]
       elabdiff.py effects PIPELINE SRC_DIR IR_DIR SPOCK_DIR EXPECTED [--max-states N]
                           [--samples K]
       elabdiff.py props   PIPELINE SRC_DIR SPOCK_DIR EXPECTED --spock-bin BIN --exporter DUMP [--only SUBSTR]
       elabdiff.py props-inventory (--write | --base REV)
       elabdiff.py verdicts PIPELINE SRC_DIR SPOCK_BIN WORK --min-agree N [--timeout S]
                           [--allow FILE] [--spock DIR] [--only SUBSTR] [--jobs J]
                           [--models FILE] [--refused LEDGER]
       elabdiff.py trir    PIPELINE GRAPHS_JSONL IR_DIR WORK [--max-states N] [--samples K]
                           [--timeout S] [--max-wider N] [--refused LEDGER]

SRC_DIR holds one source graph per file (`graphs` splits `surface_ast_dump`'s lines into it),
and IR_DIR what tools/spock/ir_dump.rs wrote for the same spock tree. GRAPH_DUMP is
`surface_ast_dump`. PIPELINE is formal/Pipeline's executable.

graphs   each line of GRAPHS_JSONL into SRC_DIR/<file>.json, named as ir_dump names the file.

geng     the source graphs the Lean theorems mention (GEN below; GRAPHS_JSONL:
         `surface_ast_dump`'s lines, one per entry), as JSON strings in Lean modules, which the
         theorems read through `Tr.Frontend.ofJson`; with --check, fails unless the committed
         modules are what the exporter gives now.
census   which models the translator accepts (each file's source graph holds the files it
         uses), and the reasons it rejects the rest.
diff     the pointwise diff (`pipeline diff`) of every accepted model; fails on a mismatch.
         With --refused LEDGER, also on a model it does not compare (census refusal, diff
         rejection, no IR) that LEDGER does not list, and on a listed model it compares now.
refines  every corpus refinement of EXPECTED (`spec model k | outcome`): `pipeline refine`
         must print the listed outcome (`refines`, or the reason the translator rejects the
         model), and where it refines, `pipeline refdiff` (the mapping, the spec's steps and
         both sides' fairness against spock's IR) must find no mismatch.
effects  M11, the effect form (`Tr.trFx`: operations kept, the handler apart) of every model
         of the files EXPECTED names (`spec model | verdict [| K refines] [| no ir]`):
         `pipeline fxcheck` must give the verdict (`safe`; `unsafe`, the handler-substituted
         model is not; `stranded`, a reachable state breaks the commit rule; or the reason
         the translator rejects the model), `pipeline fxrefine` the outcome of refinement K, and
         `pipeline fxdiff` / `fxrefdiff` (the effect form with its handler substituted, against
         spock's IR) must find no mismatch. `no ir`: spock refuses the file. Fails on a model
         of these files, or a file of examples/effects, that EXPECTED does not list.
props    S3b, full temporal accounting across specs and examples. Re-export with
         surface_ast_dump --inventory, reconcile the split graphs and Lean census,
         then compare both checkers with EXPECTED. --only is investigative.
         --inventory-base REV also checks the generated headline inventory and losses.
props-inventory  Regenerate from the reviewed ledger or check it against a git base.
         Use --write after updating the ledger, then --base origin/main before submitting.
verdicts the binary users run against Lean, on every model the translator accepts: `spock check
         --json` (the JIT, the VM, and the JIT with `--reduce`) and `pipeline verdict`, which is `SafeC` by
         `checkTreeC_sound` or `¬ SafeC` by `refuteCB_sound` or `initialChecksC_complete`.
         Matching empty-init errors are counted apart from safety agreements. Verdicts must agree, and
         for complete, unreduced safe searches so must the distinct states, generated transitions
         and depth (not under a symmetry, which spock counts by representatives).
         Lean's `unknown` (search limits, timeout), spock's timeouts and `partial` (spock
         stopped at a failed `refines`, see `refinement_failed`) are counted apart,
         never as agreement; a disagreement is re-run in fresh processes. Fails on any
         disagreement not listed in ALLOW (`spec model | why`), on a listed one that agrees,
         on an engine `internal` error, and on fewer than N agreeing models.
         `--models FILE` keeps only the listed `spec model` lines (the PR subset).
         `--refused LEDGER` holds the census' refusals (the whole corpus, whatever
         --models keeps) against LEDGER, as `diff` does.
trir     the typed translator on a corpus given as one GRAPHS_JSONL (spock's check cases):
         `pipeline trcensus` (which models the translator accepts, its refusals by reason),
         then `pipeline trirdiff`, the pointwise diff against spock's IR, of every model it
         accepts. Fails on more than --max-wider models (default 0) that spock refuses and the
         translator accepts, and on a diff that does not agree. `--refused LEDGER` holds the
         translator's refusals against LEDGER as `diff` does (ci/refusals.py): every model
         check accepts and the translator refuses is a feature of the language without a Lean
         verdict.
mutants  one-token mutants of the functions and actions of MUTATED specs: the mutant's tree
         against the original's IR. Reports those the diff kills, and of those, how many
         leave the state and transition counts unchanged (count matching misses them).
"""
import argparse, collections, concurrent.futures, glob, json, os, re, shutil, subprocess, sys, tempfile, time

import refusals

# (spec under the spock tree, Lean definition, module under Surface/GenG)
GEN = [("specs/token_ring.spock", "tokenRing", "TokenRing"),
       ("specs/paxos.spock", "paxos", "Paxos"),
       ("specs/lost_update.spock", "lostUpdate", "LostUpdate")] + [
    # M6a: the corpus refinements re-proved in Proofs/ElabRefine*.lean, and the files they use.
    (f"specs/{f}.spock", f[0] + f.title().replace("_", "")[1:], f.title().replace("_", ""))
    for f in ["increment_locked", "increment_abstract", "increment_racy", "peterson", "lock",
              "ewd840", "sync_termination_detection", "pcr_product", "pcr_stages", "pcr_clean",
              "voting", "consensus", "voucher_transaction", "voucher_life_cycle", "barriers",
              "barrier", "german_control", "german_cmp_with_mutex", "german_data",
              # sequences, recursive functions, patterns, a used file's methods
              "increment_seq", "write_through_cache", "internal_memory", "scheduling_allocator",
              "simple_allocator", "allocator_implementation", "tlcmc", "mc_reachability",
              "vote_proof", "par_reach", "reachable", "lock_hs",
              # F0017 M2a and ML-L: the proof certificates of `four`, and the spec it refines
              "ewd998", "async_termination_detection"]] + [
    # An effect bound to a handler; and, not corpus, fairness on both sides (ci/fair) and
    # fairness outside `next` (ci/vacuous).
    ("../ci/fair/gate.spock", "gate", "Gate"), ("../ci/fair/gate_spec.spock", "gateSpec", "GateSpec"),
    ("examples/effects/token_ring.spock", "effectsTokenRing", "EffectsTokenRing"),
    ("examples/effects/ring_spec.spock", "ringSpec", "RingSpec"),
    ("../ci/vacuous/phantom.spock", "phantom", "Phantom"),
    ("../ci/vacuous/tick_spec.spock", "tickSpec", "TickSpec"),
    # M9: a model whose step overflows 64-bit integers.
    ("../ci/overflow/overflow.spock", "overflow", "Overflow"),
    # M10: step properties, a terminal predicate, state and step constraints
    # (Proofs/ElabConstrained*.lean).
    ("specs/hour_clock.spock", "hourClock", "HourClock"),
    ("specs/fifo.spock", "fifo", "Fifo"), ("specs/tcp.spock", "tcp", "Tcp"),
    ("examples/reset_cause.spock", "resetCause", "ResetCause"),
    ("examples/snapshot_order.spock", "snapshotOrder", "SnapshotOrder"),
    ("examples/seat_reservations.spock", "seatReservations", "SeatReservations"),
    # M10: `subsets`, `enabled`, a comprehension over a set of sequences, a model without
    # states (Proofs/ElabWider*.lean).
    ("specs/missionaries_and_cannibals.spock", "missionariesAndCannibals", "MissionariesAndCannibals"),
    ("specs/dining_philosophers.spock", "diningPhilosophers", "DiningPhilosophers"),
    ("specs/simple_math.spock", "simpleMath", "SimpleMath"),
    ("specs/majority.spock", "majority", "Majority"),
    # M13: a violated `eventually(always(p))` (ci/live).
    ("../ci/live/token_ring_bump.spock", "tokenRingBump", "TokenRingBump"),
    # M11: handlers that break the ring, and a guard on an operation's result (ci/effects).
    ("../ci/effects/ring_mutants.spock", "ringMutants", "RingMutants"),
    ("../ci/effects/ring_strict.spock", "ringStrict", "RingStrict")]

# spec -> the models a mutant is diffed on, cheapest first; a model's reachable states are
# only explored when its exploration is cheap (token ring's 46,656 initial states are not).
MUTATED = {"specs/token_ring.spock": [("six", 0)],
           "specs/paxos.spock": [("one_acceptor", 500), ("three_acceptors", 300)],
           "specs/lost_update.spock": [("two_procs", 500)],
           # Sequences (`elab` lays them out itself), a recursive function and patterns.
           "specs/write_through_cache.spock": [("two_procs", 300)],
           "specs/scheduling_allocator.spock": [("refinement", 300), ("three_clients", 300)],
           "specs/increment_seq.spock": [("seq_threads", 500)],
           # M10: step properties, state and step constraints, a terminal predicate.
           "specs/hour_clock.spock": [("hc2", 100), ("live", 100)],
           "specs/history_idioms.spock": [("clean", 300), ("skip_step", 300),
                                          ("revise_ready_step", 300), ("ship_held_step", 300),
                                          ("unhold_ship_step", 300)],
           "specs/fifo.spock": [("three_messages", 300)],
           "specs/tcp.spock": [("two_peers", 300)],
           "examples/reset_cause.spock": [("one_reader", 100)],
           "examples/snapshot_order.spock": [("two_views", 100)],
           "examples/seat_reservations.spock": [("first_booking_wins", 100)]}

def stem(spec):
    return spec.replace("/", "_")[: -len(".spock")]

def run(cmd, timeout=None):
    return subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)

def geng(a):
    """`gen` for the translator: each GEN spec's source graph (`surface_ast_dump`'s line whose
    entry is the spec) as a JSON string in a module under Surface/GenG."""
    graphs = {}
    for line in open(a.graphs):
        if line.strip():
            graphs[json.loads(line)["entry"]] = line
    stale, missing = [], []
    with tempfile.TemporaryDirectory() as tmp:
        for spec, name, module in GEN:
            if spec not in graphs:
                missing.append(spec)
                continue
            g = os.path.join(tmp, module + ".json")
            open(g, "w").write(graphs[spec])
            r = run([a.pipeline, "leangraph", g, name, spec])
            if r.returncode != 0:
                sys.exit(f"{spec}: {r.stderr}")
            path = os.path.join(a.gen, module + ".lean")
            if a.check:
                if not os.path.exists(path) or open(path).read() != r.stdout:
                    stale.append(path)
            else:
                open(path, "w").write(r.stdout)
    if missing:
        sys.exit("no source graph for: " + ", ".join(missing))
    if stale:
        sys.exit("not what the exporter gives now (run `elabdiff.py geng`): " + ", ".join(stale))
    print(f"{len(GEN)} source graphs {'are current' if a.check else 'written'}")

def split_graphs(lines, out):
    """Each source graph (one line of `surface_ast_dump`) into OUT/<stem of its entry>.json, the
    name `ast_dump` gave a file's tree. Returns the entries written."""
    os.makedirs(out, exist_ok=True)
    entries = []
    for line in lines:
        if not line.strip():
            continue
        j = json.loads(line)
        if "error" in j:
            continue
        with open(os.path.join(out, stem(j["entry"]) + ".json"), "w") as graph:
            graph.write(line.rstrip("\n") + "\n")
        entries.append(j["entry"])
    return entries

def dump_graphs(tool, out, files, cwd=None):
    """`surface_ast_dump` (TOOL) of FILES, split into OUT."""
    r = subprocess.run([os.path.abspath(tool)] + files, cwd=cwd, capture_output=True, text=True)
    return split_graphs(r.stdout.splitlines(), out)

def graphs(a):
    n = len(split_graphs([l for f in a.graphs for l in open(f)], a.out))
    print(f"{n} source graphs in {a.out}")

def specs_by_ast(spock_dir, ast_dir):
    """AST file -> the spec it is the tree of, for the files under the spock tree and ci/."""
    out = {}
    for top in ["specs", "examples", "../ci"]:
        for d, _, fs in os.walk(os.path.join(spock_dir, top)):
            for f in fs:
                if f.endswith(".spock"):
                    spec = os.path.relpath(os.path.join(d, f), spock_dir)
                    out[os.path.join(ast_dir, stem(spec) + ".json")] = spec
    return out

def census_lines(pipeline, ast_dir, spock_dir):
    specs = specs_by_ast(spock_dir, ast_dir)
    lines = []
    for f in sorted(os.path.join(ast_dir, f) for f in os.listdir(ast_dir) if f.endswith(".json")):
        r = run([pipeline, "census", f])
        if r.returncode != 0:
            sys.exit(r.stderr)
        lines += [json.loads(l) for l in r.stdout.splitlines()]
    return lines

def reason(error):
    """A rejection's reason without its names, so that like reasons count together."""
    for pat, sub in [(r"unsupported method (\w+) on .*", r"unsupported method \1"),
                     (r"unknown name .*", "unknown name (another file's, or a builtin)"),
                     (r"unsupported call (\w+::)?\w+", "unsupported call (another file's, or a builtin)"),
                     (r"the model setting (\w+)", r"the model setting \1"),
                     (r"^\w+ is recursive", "a recursive function"),
                     (r"a binder over .*", "a binder over a type or value that is not a set of scalars"),
                     (r"an index into .*", "an index into a sequence or tuple"),
                     (r"the field \w+ of .*", "a field of a value whose type is not known"),
                     (r"- on .*|\| on .*|& on .*|in on .*", "an operator on a sequence, map or unknown type"),
                     (r"a match without an arm for \w+", "a match with a binding or literal pattern"),
                     (r"a match on .*", "a match on a value that is not a variant"),
                     (r"pattern \w+: .*", "a nested pattern"),
                     (r"unsupported type .*|unknown type .*", "a type of another file, Nat or a bit vector"),
                     (r"\w+: wrong number of arguments", "a call with named or missing arguments"),
                     (r"len: .*", "len of a set or map over a type that is not enumerable"),
                     (r"maps: .*", "maps over a domain that is not closed"),
                     (r"\w+ has no (method|field) \w+", "a method or field of another impl"),
                     (r"(init|next|invariants|assumptions|predicate): .*", "a model entry that is not State::f")]:
        if re.fullmatch(pat, error) or re.match(pat + "$", error):
            return re.sub(pat, sub, error)
    return error

def census(a, quiet=False):
    lines = census_lines(a.pipeline, a.ast, a.spock)
    ok = [l for l in lines if l["ok"]]
    full = [l for l in ok if not l["ignored"]]
    reasons = collections.Counter(reason(l["error"]) for l in lines if not l["ok"])
    ignored = collections.Counter(k for l in ok for k in l["ignored"])
    files = collections.defaultdict(list)
    for l in lines:
        files[l["spec"]].append(l["ok"])
    untyped = [l for l in ok if not l.get("typed", {}).get("ok")]
    summary = {"files": len(files), "models": len(lines), "models_accepted": len(ok),
               "models_accepted_untyped": len(untyped),
               "models_accepted_nothing_ignored": len(full),
               "files_all_models_accepted": sum(all(v) for v in files.values()),
               "files_some_model_accepted": sum(any(v) for v in files.values()),
               "ignored_settings": dict(ignored.most_common()),
               "rejections": dict(reasons.most_common())}
    os.makedirs(a.work, exist_ok=True)
    json.dump({"summary": summary, "models": lines}, open(os.path.join(a.work, "census.json"), "w"), indent=1)
    if not quiet:
        print(json.dumps({k: v for k, v in summary.items() if k != "rejections"}))
        for r, n in reasons.most_common(15):
            print(f"  {n:4} {r}")
        # Every model the translator gives is well typed (`Model.typeOf`, sound by `typeOf_sound`).
        for l in untyped:
            print(f"not well typed: {l['spec']} {l['model']}: {l['typed']['error']}")
        if untyped:
            sys.exit(1)
    return lines

def uses(spock_dir, spec):
    """The files a spec uses, transitively, as `module=AST` arguments' (module, spec) pairs."""
    here, seen, todo = os.path.dirname(spec), [], [spec]
    while todo:
        src = open(os.path.join(spock_dir, todo.pop())).read()
        for m in re.findall(r"^use (\w+)", src, re.M):
            dep = os.path.join(here, m + ".spock")
            if (m, dep) not in seen:
                seen.append((m, dep)); todo.append(dep)
    return seen

def refines(a):
    bad = 0
    for line in open(a.expected):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        sm, want = (x.strip() for x in line.split("|", 1))
        spec, model, k = sm.split()
        ast = os.path.join(a.ast, stem(spec) + ".json")
        t0 = time.time()
        got = run([a.pipeline, "refine", ast, model, k]).stdout.strip()
        outcome = got.split(":", 1)[0] if got.startswith("refines") else got
        note = ""
        if outcome == "refines":
            ir = os.path.join(a.ir, f"{stem(spec)}__{model}.json")
            r = run([a.pipeline, "refdiff", ast, model, k, ir, str(a.max_states)])
            try:
                d = json.loads(r.stdout.splitlines()[-1])
            except (IndexError, ValueError):
                d = {"rejected": r.stderr[-300:]}
            if d.get("rejected") or d.get("mismatched"):
                bad += 1
                note = f"; diff against spock's IR: {d.get('rejected') or d['mismatches']}"
            else:
                note = f"; diff agrees at {d['states']} states ({d['agree']} comparisons, {d['inconclusive']} inconclusive)"
        if outcome != want:
            bad += 1
            note += f"; EXPECTED {want}"
        print(f"{spec} {model} #{k}: {got}{note} [{time.time() - t0:.1f} s]", flush=True)
    sys.exit(1 if bad else 0)

def props(a):
    from props import check_inventory, compare, expectations
    try:
        if a.cmd == "props-inventory":
            check_inventory(a.expected, expectations(a.expected, None), a.inventory_base, a.write)
        else:
            compare(a, stem)
    except (ValueError, KeyError, TypeError, OSError) as e:
        sys.exit(f"property comparison failed: {e}")

def discipline(a):
    """The handle discipline of the effect form (F0019 S3c): spock's effect test cases through
    `pipeline fxcensus`. EXPECTED lines are `CASE MODEL | ok`, `CASE MODEL | refused`, or
    `CASE MODEL | ok, spock refuses` (Lean accepts more than Rust: the commit rule is decided
    per reachable state, and a type named where no handle moves is not refused). Each line is
    also checked against spock's own verdict in effect_cases/VERDICTS."""
    tests = os.path.join(a.spock, "crates", "spock_types", "tests")
    rust = {}
    for line in open(os.path.join(tests, "effect_cases", "VERDICTS")):
        f = line.rstrip("\n").split("\t")
        if len(f) >= 3 and f[1] == "both":
            rust[f[0]] = f[2]
    want = collections.OrderedDict()
    for line in open(a.expected):
        line = line.strip()
        if line and not line.startswith("#"):
            cm, verdict = (x.strip() for x in line.split("|", 1))
            want[tuple(cm.split())] = verdict
    work = tempfile.mkdtemp()
    files = sorted(glob.glob(os.path.join(tests, "*_cases", "*.spock")))
    dump_graphs(a.graph_dump, work, [os.path.abspath(f) for f in files])
    bad, seen = 0, set()
    for f in files:
        case = os.path.basename(f)[:-6]
        dumped = [j for j in glob.glob(os.path.join(work, "*.json")) if j.endswith("_cases_" + case + ".json")]
        if not dumped:
            continue
        for line in run([a.pipeline, "fxcensus", dumped[0]]).stdout.splitlines():
            j = json.loads(line)
            key = (case, j["model"])
            seen.add(key)
            r = rust.get(case)
            got = "ok" if j["ok"] else "refused"
            if got == "ok" and r is not None and r != "ok":
                got = "ok, spock refuses"
            note = "" if j["ok"] else f" ({j['error']})"
            if key not in want:
                bad += 1
                note += f"; NOT IN {a.expected}"
            elif want[key] != got:
                bad += 1
                note += f"; EXPECTED {want[key]}"
            print(f"{case} {j['model']}: {got}{note}", flush=True)
    for key in want:
        if key not in seen:
            bad += 1
            print(f"{key[0]} {key[1]}: MISSING")
    lean_more = sum(1 for k in seen if want.get(k) == "ok, spock refuses")
    print(f"{len(seen)} models; {lean_more} that spock refuses and the effect form accepts")
    sys.exit(1 if bad else 0)

def fx_verdict(line):
    """`pipeline fxcheck`'s line as a verdict of EXPECTED."""
    if line.startswith("rejected: "):
        return line
    if line.startswith("safe: "):
        return "safe"
    if "substituted model not safe" in line:
        return "unsafe"
    m = re.search(r"(\d+) states break the commit rule", line)
    return "stranded" if m and int(m.group(1)) else line

def last_json(r):
    try:
        return json.loads(r.stdout.splitlines()[-1])
    except (IndexError, ValueError):
        return {"rejected": r.stderr[-300:] or "no output"}

def effects(a):
    want = collections.OrderedDict()
    for line in open(a.expected):
        line = line.strip()
        if line and not line.startswith("#"):
            sm, verdict, *rest = (x.strip() for x in line.split("|"))
            want[tuple(sm.split())] = (verdict, rest)
    specs = sorted({spec for spec, _ in want})
    bad, seen = 0, set()
    def fail(msg):
        nonlocal bad
        bad += 1
        return f"; FAILED: {msg}"
    for d, _, fs in os.walk(os.path.join(a.spock, "examples", "effects")):
        for f in fs:
            spec = os.path.relpath(os.path.join(d, f), a.spock)
            if f.endswith(".spock") and spec not in specs and re.search(r"^model ", open(os.path.join(d, f)).read(), re.M):
                print(f"{spec}{fail('not in ' + a.expected)}")
    for spec in specs:
        ast = os.path.join(a.ast, stem(spec) + ".json")
        r = run([a.pipeline, "fxcensus", ast])
        if r.returncode != 0:
            sys.exit(f"{spec}: {r.stderr}")
        for l in (json.loads(x) for x in r.stdout.splitlines()):
            model, note = l["model"], ""
            seen.add((spec, model))
            if (spec, model) not in want:
                print(f"{spec} {model}{fail('not in ' + a.expected)}")
                continue
            verdict, rest = want[(spec, model)]
            got = run([a.pipeline, "fxcheck", ast, model]).stdout.strip()
            if fx_verdict(got) != verdict:
                note += fail(f"expected {verdict}")
            if l["ok"]:
                ir = os.path.join(a.ir, f"{stem(spec)}__{model}.json")
                if "no ir" in rest:
                    note += fail("there is an IR") if os.path.exists(ir) else "; no IR to diff against"
                else:
                    d = last_json(run([a.pipeline, "fxdiff", ast, model, ir, str(a.max_states),
                                       str(a.samples), "1"]))
                    if d.get("rejected") or d.get("mismatched"):
                        note += fail(f"diff against spock's IR: {d.get('rejected') or d['mismatches'][:3]}")
                    else:
                        note += (f"; diff agrees ({d['agree']} comparisons at {d['states']} states and "
                                 f"{d['sampled']} samples, {d['inconclusive']} inconclusive)")
                for k, outcome in (x.split(None, 1) for x in rest if x != "no ir"):
                    rgot = run([a.pipeline, "fxrefine", ast, model, k]).stdout.strip()
                    note += f"; refinement {k}: {rgot}"
                    if rgot.split(":", 1)[0] != outcome:
                        note += fail(f"expected {outcome}")
                    if "no ir" not in rest:
                        d = last_json(run([a.pipeline, "fxrefdiff", ast, model, k, ir, str(a.max_states)]))
                        if d.get("rejected") or d.get("mismatched"):
                            note += fail(f"refinement diff: {d.get('rejected') or d['mismatches'][:3]}")
                        else:
                            note += f", its diff agrees ({d['agree']} comparisons)"
            print(f"{spec} {model}: {got}{note}", flush=True)
    for sm in want:
        if sm not in seen:
            print(f"{' '.join(sm)}{fail('no such model')}")
    print(f"{len(seen)} models of {len(specs)} files in the effect form; {bad} failures")
    sys.exit(1 if bad else 0)

def diff_one(pipeline, ast, model, ir, max_states, samples, timeout, seed=1):
    return diff_cmd([pipeline, "diff", ast, model, ir, str(max_states), str(samples), str(seed)],
                    timeout)

def diff_cmd(cmd, timeout):
    """One run of a diff command (`pipeline diff`, `pipeline trirdiff`), classified."""
    try:
        r = run(cmd, timeout)
    except subprocess.TimeoutExpired:
        return {"class": "timeout"}
    try:
        out = json.loads(r.stdout.splitlines()[-1])
    except (IndexError, ValueError):
        return {"class": "crash", "stderr": r.stderr[-300:]}
    if "rejected" in out:
        return {"class": "rejected", "error": out["rejected"]}
    out["class"] = "mismatch" if out["mismatched"] else "agree"
    return out

def load_slow(path):
    """ci/elab_slow.txt: model -> its tags (`reachable_only`), in the file's order."""
    out = {}
    for line in open(path):
        words = line.split("#", 1)[0].split()
        if words:
            out[words[0]] = set(words[1:])
    return out

def model_key(line):
    """A census line's model as the diff, its IR file and ci/elab_refused.txt name it."""
    return f"{os.path.basename(line['spec'])[: -len('.json')]}__{line['model']}"

# What the diff does not compare: a refusal, counted against ci/elab_refused.txt.
NOT_COMPARED = ("rejected", "no_ir")

def census_refusals(every):
    """The models of census lines the translator refuses, as ci/elab_refused.txt names them."""
    return {model_key(l): f"census: {reason(l['error'])}" for l in every if not l["ok"]}

REFUSED_HEADER = [
    "The corpus models `elabdiff.py diff` does not compare: the translator refuses them",
    "(census), the diff rejects them, or spock has no IR for them. CI fails on a refusal",
    "not listed here and on a listed model that is compared now (ci/refusals.py).",
    "`elabdiff.py verdicts --refused` holds its census refusals against the same list.",
    "Regenerate with `elabdiff.py diff ... --refused ci/elab_refused.txt --update-refusals`."]

def diff(a):
    every = census(a, quiet=True)
    lines = [l for l in every if l["ok"]]
    refused = census_refusals(every)
    specs = specs_by_ast(a.spock, a.ast)
    allow = set(open(a.allow).read().split()) if a.allow else set()
    todo = [l for l in lines if not (a.only and a.only not in model_key(l))]

    def one(l):
        name = model_key(l)
        ir = os.path.join(a.ir, name + ".json")
        if not os.path.exists(ir):
            res = {"class": "no_ir"}
        else:
            t0 = time.time()
            # A model whose samples are known to exceed the timeout skips straight to its states.
            samples = 0 if "reachable_only" in a.slow.get(name, ()) else a.samples
            res = diff_one(a.pipeline, l["spec"], l["model"], ir, a.max_states, samples, a.timeout)
            if samples < a.samples:
                res["reachable_only"] = True
            elif res["class"] == "timeout" and a.samples:
                # A step may cost too much at a random typed state (the subsets of a large
                # set, say): the states of the model alone.
                res = diff_one(a.pipeline, l["spec"], l["model"], ir, a.max_states, 0, a.timeout)
                res["reachable_only"] = True
            res["secs"] = round(time.time() - t0, 2)
        res["model"] = name
        if res["class"] == "mismatch" and name in allow:
            res["class"] = "known_mismatch"
        extra = res.get("mismatches", [res.get("error", "")])[:1] if res["class"] != "agree" else ""
        if res.get("reachable_only"):
            extra = "the states of the model only: the samples timed out"
        print(f"{res['class']:9} {name} states={res.get('states', '-')} sampled={res.get('sampled', '-')} "
              f"agree={res.get('agree', '-')} secs={res.get('secs', '-')} {extra}", flush=True)
        return res

    # Each model is its own `pipeline` process: `--jobs` of them at once, those of `--slow`
    # first so that a long model does not end the run alone. The report keeps the census' order.
    rank = {m: i for i, m in enumerate(a.slow)}
    order = sorted(todo, key=lambda l: rank.get(model_key(l), len(rank)))
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        done = dict(zip(map(model_key, order), pool.map(one, order)))
    results = [done[model_key(l)] for l in todo]
    c = collections.Counter(r["class"] for r in results)
    totals = {"models": len(results), **c,
              "states": sum(r.get("states", 0) for r in results),
              "sampled": sum(r.get("sampled", 0) for r in results),
              "comparisons_agreeing": sum(r.get("agree", 0) for r in results),
              "inconclusive": sum(r.get("inconclusive", 0) for r in results),
              "reachable_only": [r["model"] for r in results if r.get("reachable_only")]}
    json.dump({"totals": totals, "models": results}, open(os.path.join(a.work, "diff.json"), "w"), indent=1)
    print(json.dumps(totals))
    for r in results:
        if r["class"] in NOT_COMPARED:
            refused[r["model"]] = f"{r['class']}: {r.get('error', 'spock has no IR for it')}"
    compared = {r["model"] for r in results if r["class"] not in NOT_COMPARED}
    # A partial run (--only) sees a few models: the ledger is the whole corpus'.
    ledger_ok = a.only or not a.refused or refusals.check(
        a.refused, refused, compared, a.update_refusals, REFUSED_HEADER)
    if c["mismatch"] or c["crash"] or c["timeout"] or not ledger_ok:
        sys.exit(1)

TR_REFUSED_HEADER = [
    "The models spock's checker accepts that the typed translator refuses: features of the",
    "language that have no Lean verdict yet (F0019, 'Closing the refusals'). CI fails on a",
    "refusal not listed here and on a listed model the translator accepts now (ci/refusals.py).",
    "Regenerate with `elabdiff.py trir ... --refused LEDGER --update-refusals`."]

def trir(a):
    r = run([a.pipeline, "trcensus", a.graphs, str(a.max_wider)])
    lines = [json.loads(l) for l in r.stdout.splitlines() if l.startswith('{"') and '"spec"' in l]
    print("\n".join(l for l in r.stdout.splitlines() if not (l.startswith('{"') and '"spec"' in l)))
    if r.returncode != 0:
        sys.exit("the translator accepts a model spock refuses" + r.stderr[-300:])
    ledger_ok = not a.refused or refusals.check(
        a.refused, {f"{stem(l['spec'])}__{l['model']}": l["error"] for l in lines if not l["ok"]},
        {f"{stem(l['spec'])}__{l['model']}" for l in lines if l["ok"]}, a.update_refusals,
        TR_REFUSED_HEADER)
    results, c = [], collections.Counter()
    for l in lines:
        if not l["ok"]:
            continue
        name = f"{stem(l['spec'])}__{l['model']}"
        ir = os.path.join(a.ir, name + ".json")
        if not os.path.exists(ir):
            res = {"class": "no_ir"}
        else:
            cmd = [a.pipeline, "trirdiff", a.graphs, l["spec"], l["model"], ir, str(a.max_states)]
            res = diff_cmd(cmd + [str(a.samples), "1"], a.timeout)
            if res["class"] == "timeout" and a.samples:
                res = diff_cmd(cmd + ["0", "1"], a.timeout)
                res["reachable_only"] = True
        res["model"] = name
        c[res["class"]] += 1
        results.append(res)
        extra = res.get("mismatches", [res.get("error", res.get("stderr", ""))])[:1] if res["class"] != "agree" else ""
        if res.get("reachable_only"):
            extra = "the states of the model only: the samples timed out"
        print(f"{res['class']:9} {name} states={res.get('states', '-')} sampled={res.get('sampled', '-')} "
              f"agree={res.get('agree', '-')} inconclusive={res.get('inconclusive', '-')} "
              f"skipped={res.get('skipped', '-')} {extra}", flush=True)
    totals = {"models": len(results), **c,
              "comparisons_agreeing": sum(r.get("agree", 0) for r in results),
              "inconclusive": sum(r.get("inconclusive", 0) for r in results)}
    os.makedirs(a.work, exist_ok=True)
    json.dump({"totals": totals, "models": results}, open(os.path.join(a.work, "trir.json"), "w"), indent=1)
    print(json.dumps(totals))
    # Every model compared must agree: the translator has no other evidence for these.
    if c["agree"] != len(results) or not ledger_ok:
        sys.exit(1)

# One-token mutations: (pattern, replacement).
OPS = [(r">=", ">"), (r"<=", "<"), (r"(?<![=!<>-])>(?![=>])", ">="), (r"(?<![=!<>-])<(?![=<])", "<="),
       (r"==(?!>)", "!="), (r"!=", "=="), (r"&&", "||"), (r"\|\|", "&&"), (r"==>", "&&"),
       (r"\ball\b", "exists"), (r"\bexists\b", "all"), (r"\+ 1\b", "+ 2"), (r"- 1\b", "- 2"),
       (r"-1\b", "0"), (r"!(?=[a-z(])", ""), (r"\bin\b(?= self|\s+q\b)", "!= "),
       # sequences: the rest of a queue for the queue, a range from 1 for one from 0
       (r"\.tail\(\)", ""), (r"\b0\.\.", "1.."),
       (r"%", "/"), (r"\btrue\b", "false"), (r"\bfalse\b", "true")]

# M10. In a predicate of a step, `fn f(self, next: State)`: one state for the other.
STEP_OPS = [(r"\bnext\b", "self"), (r"\bself\b", "next")]

# M10. In a model's settings: a list of constraints or step properties emptied, a step
# property made a step constraint and back, the terminal predicate dropped. spock's IR of
# the original keeps the setting, so the diff's comparison of the settings must kill each.
SETTING_OPS = [(r"\b(constraints|step_constraints|step_properties) = \[[^\]]+\]", r"\1 = []"),
               (r"\bstep_properties(?= = \[[^\]])", "step_constraints"),
               (r"\bstep_constraints(?= = \[[^\]])", "step_properties"),
               (r"\bterminal = [^;]+;", "")]

def braces(src, i):
    """The end of the block that opens at `src[i]`."""
    depth, j = 0, i
    while True:
        depth += {"{": 1, "}": -1}.get(src[j], 0)
        if depth == 0:
            return j
        j += 1

def bodies(src):
    """(kind, name, start, end, ops) of every `fn` and `action` body, and of every `model`
    and `spec` block (kind `model`): where each list of operators applies."""
    out = []
    for m in re.finditer(r"\b(fn|action)\s+(\w+)\s*\(", src):
        i = src.index("{", m.end())
        step = re.match(r"\s*self\s*,\s*\w+\s*:\s*State\s*\)", src[m.end():i])
        out.append((m.group(1), m.group(2), i, braces(src, i), OPS + (STEP_OPS if step else [])))
    for m in re.finditer(r"^(?:model|spec)\s+(\w+)[^{\n]*\{", src, re.M):
        out.append(("model", m.group(1), m.end() - 1, braces(src, m.end() - 1), SETTING_OPS))
    return out

def mutants_of(src):
    """(kind, function, line, description, mutated source) for each mutation site."""
    comment = [(m.start(), m.end()) for m in re.finditer(r"//[^\n]*", src)]
    for kind, name, lo, hi, ops in bodies(src):
        for pat, rep in ops:
            for m in re.finditer(pat, src[lo:hi]):
                s, e = lo + m.start(), lo + m.end()
                new = m.expand(rep)
                if any(a <= s < b for a, b in comment) or src[s:e] == new:
                    continue
                line = src.count("\n", 0, s) + 1
                yield kind, name, line, f"{src[s:e]} -> {new or '(dropped)'}", src[:s] + new + src[e:]

def mutants(a):
    os.makedirs(a.work, exist_ok=True)
    report, c = [], collections.Counter()
    for spec, models in MUTATED.items():
        if a.only and a.only not in spec:
            continue
        # `spec` is under `specs/` or `examples/` of the spock tree that holds SPECS_DIR.
        top, rel = spec.split("/", 1)
        specs = os.path.join(os.path.dirname(os.path.abspath(a.specs)), top)
        src_path = os.path.join(specs, rel)
        src = open(src_path).read()
        # The mutant stands where the original does, among copies of the other files, so that
        # its `use`s resolve.
        root = os.path.join(a.work, "root", top)
        shutil.rmtree(os.path.join(a.work, "root"), ignore_errors=True)
        os.makedirs(root)
        for f in os.listdir(specs):
            if f != os.path.basename(src_path):
                (shutil.copytree if os.path.isdir(os.path.join(specs, f)) else shutil.copy)(
                    os.path.join(specs, f), os.path.join(root, f))
        mut_path = spec
        cwd = os.path.join(a.work, "root")
        out = os.path.join(a.work, "out")
        os.makedirs(out, exist_ok=True)
        orig_ast = os.path.join(out, "orig.json")
        def export(tool, text):
            open(os.path.join(cwd, mut_path), "w").write(text)
            for f in os.listdir(out):
                if f != "orig.json":
                    os.remove(os.path.join(out, f))
            if tool == a.graph_dump:
                dump_graphs(tool, out, [mut_path], cwd)
                return ""
            r = subprocess.run([os.path.abspath(tool), os.path.abspath(out), mut_path], cwd=cwd,
                               capture_output=True, text=True)
            return r.stdout
        export(a.graph_dump, src)
        os.rename(os.path.join(out, stem(spec) + ".json"), orig_ast)
        def counts(ast, model):
            # A mutant without a constraint may have no finite count.
            try:
                r = run([a.pipeline, "count", ast, model], 30)
            except subprocess.TimeoutExpired:
                return None
            return r.stdout.strip() if r.returncode == 0 else None
        orig_counts = {m: counts(orig_ast, m) for m, _ in models}
        # Export every mutant first (one file at a time stands at `mut_path`), each graph to
        # its own file; then diff them, `--jobs` `pipeline` processes at once.
        todo = []
        for i, (kind, fn, line, what, text) in enumerate(mutants_of(src)):
            entry = {"spec": spec, "kind": kind, "fn": fn, "line": line, "mutation": what}
            # spock must accept the mutant: a mutant that does not type-check is no test.
            if '"error"' in export(a.ir_dump, text) or not any(f != "orig.json" for f in os.listdir(out)):
                entry["class"] = "invalid"
                todo.append((entry, None))
                continue
            export(a.graph_dump, text)
            ast = os.path.join(a.work, "trees", f"{stem(spec)}-{i}.json")
            os.makedirs(os.path.dirname(ast), exist_ok=True)
            os.replace(os.path.join(out, stem(spec) + ".json"), ast)
            todo.append((entry, ast))

        def judge(job, spec=spec, models=models, orig_counts=orig_counts, counts=counts):
            entry, ast = job
            if ast is None:
                return entry
            kind, fn = entry["kind"], entry["fn"]
            entry["class"] = "survived"
            # A mutant of a model's settings is diffed on that model.
            own = os.path.join(a.ir, f"{stem(spec)}__{fn}.json")
            on = [(fn, models[0][1])] if kind == "model" and os.path.exists(own) else models
            for model, max_states in on:
                ir = os.path.join(a.ir, f"{stem(spec)}__{model}.json")
                full = max_states or (5000 if fn == "init" else 0)
                res = diff_one(a.pipeline, ast, model, ir, full, a.samples, 600)
                if res["class"] == "mismatch":
                    entry.update({"class": "killed", "by": model, "evidence": res["mismatches"][:1]})
                    break
                if res["class"] != "agree":
                    entry.update({"class": res["class"], "error": res.get("error")})
                    break
            if entry["class"] in ("killed", "survived"):
                entry["counts_unchanged"] = all(counts(ast, m) == orig_counts[m] for m, _ in models)
            return entry

        with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
            for entry in pool.map(judge, todo):
                c[(spec, entry["kind"], entry["class"])] += 1
                if entry.get("counts_unchanged") and entry["class"] == "killed":
                    c[(spec, entry["kind"], "killed_that_counts_miss")] += 1
                report.append(entry)
                print(f"{entry['class']:9} {spec}:{entry['line']} {entry['kind']} {entry['fn']}: {entry['mutation']}"
                      + (f"  [counts unchanged]" if entry.get("counts_unchanged") else "")
                      + (f"  {entry.get('error')}" if entry.get("error") else ""), flush=True)
    totals = collections.defaultdict(dict)
    for (spec, kind, cls), n in sorted(c.items()):
        totals[f"{spec} {kind}"][cls] = n
    json.dump({"totals": totals, "mutants": report}, open(os.path.join(a.work, "mutants.json"), "w"), indent=1)
    print(json.dumps(totals, indent=1))
    survived = [m for m in report if m["class"] == "survived"]
    known = set(open(a.expected).read().split("\n")) if a.expected else set()
    fresh = [m for m in survived if f"{m['spec']}:{m['line']} {m['mutation']}" not in known]
    print(f"{sum(m['class'] == 'killed' for m in report)} killed, {len(survived)} survived "
          f"({len(survived) - len(fresh)} listed as expected), "
          f"{sum(m['class'] == 'invalid' for m in report)} invalid")
    if fresh or not report:
        sys.exit(1)

# spock check's outcome kinds against Lean's `SafeC`, which leaves liveness and refinement
# out. A temporal violation counts as safe even if it stopped the search at init.
SAFE_KINDS = {"ok", "property"}
UNSAFE_KINDS = {"invariant", "assumption", "step_property", "deadlock"}

# spock check's runs per model: the default backend (the JIT), the VM, and the JIT with the
# state-space reductions. Counts are compared on the first two.
MODES = {"plain": ([], {}), "vm": ([], {"SPOCK_VM": "1"}), "reduce": (["--reduce"], {})}
COUNTED = ("plain", "vm")

def spock_report(spock_bin, spock_dir, spec, model, flags, timeout, env=None):
    """`spock check --json` on one model: its report; None when it ran out of time, {} when
    spock printed none."""
    cmd = [os.path.abspath(spock_bin), "check", "--json", "--no-cache", "--ignore-expect",
           "--model", model] + flags + [spec]
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, cwd=spock_dir,
                           env={**os.environ, **(env or {})})
    except subprocess.TimeoutExpired:
        return None
    out = {}
    for l in r.stdout.splitlines():
        try:
            j = json.loads(l)
        except ValueError:
            continue
        if isinstance(j, dict) and j.get("model") == model:
            out = j
    return out

def refinement_failed(rep):
    """A `refines` the model fails: spock reports it as a step property named `refines ...`,
    found during the safety search, which it stops. Lean's verdict may be either: the
    search stopped before any state that fails `SafeC`, or there is none."""
    o = rep["outcome"]
    return o["kind"] == "step_property" and o.get("name", "").startswith("refines ")

def spock_class(rep):
    """safe, unsafe, or the reason the report is no verdict (`internal` fails the run)."""
    o = rep["outcome"]
    k = o["kind"]
    if k in SAFE_KINDS:
        return "safe"
    if refinement_failed(rep):
        return "refines"
    if k in UNSAFE_KINDS:
        return "unsafe"
    if k == "error":
        # An erring step or a 64-bit overflow is a failing state of `SafeC`.
        cause = o.get("cause")
        if cause == "internal" and o.get("message") in (
                "no initial state was generated", "no initial state satisfies the constraints"):
            return "empty_init"
        if cause == "undefined" or (cause == "limit" and "overflow" in o.get("message", "")):
            return "unsafe"
        return f"error {cause}: {o.get('message', '')[:120]}"
    return f"unknown kind {k}"

def search_complete(rep):
    """An initial property failure stops search.initial before it records the first
    frontier. All other temporal failures come from checks on the complete graph."""
    kind = rep["outcome"]["kind"]
    return kind == "ok" or (kind == "property" and bool(rep.get("distinct_by_depth")))

def verdicts(a):
    every = census_lines(a.pipeline, a.ast, a.spock)
    lines = [l for l in every if l["ok"]]
    # The census covers the whole corpus whatever --models selects, so its refusals are held
    # against the ledger on every run but --only's. A model Lean leaves `unknown` (over the
    # time or state budget, which depends on the runner) is not in the ledger: --min-agree
    # bounds those.
    ledger_ok = a.only or not a.refused or refusals.check(
        a.refused, census_refusals(every), {model_key(l) for l in lines})
    spec_of = specs_by_ast(a.spock, a.ast)
    subset = None
    if a.models:
        subset = {l.strip() for l in open(a.models) if l.strip() and not l.startswith("#")}
        accepted = {f"{spec_of.get(l['spec'], l['spec'])} {l['model']}" for l in lines}
        if subset - accepted:
            sys.exit(f"in {a.models} but not accepted by the translator: {sorted(subset - accepted)}")
    jobs = []
    for l in lines:
        spec = spec_of.get(l["spec"], l["spec"])
        if a.only and a.only not in f"{spec} {l['model']}":
            continue
        if subset is not None and f"{spec} {l['model']}" not in subset:
            continue
        jobs.append((spec, l["model"], l.get("assumptions_only")))
    allow = {}
    if a.allow:
        for line in open(a.allow):
            line = line.strip()
            if line and not line.startswith("#"):
                sm, why = (x.strip() for x in line.split("|", 1))
                allow[sm] = why
    t_start = time.time()

    def engine_reports(spec, model):
        return {mode: spock_report(a.spock_bin, a.spock, spec, model, flags, a.timeout, env)
                for mode, (flags, env) in MODES.items()}

    decided = ("safe", "unsafe", "no_states", "empty_init")

    def lean_verdict(job):
        spec, model, stateless = job
        t0 = time.time()
        try:
            r = run([a.pipeline, "verdict", os.path.join(a.ast, stem(spec) + ".json"), model],
                    timeout=a.timeout)
            lean = last_json(r)
            if lean.get("model") != model:
                lean = {"rejected": f"no verdict for {model} (exit {r.returncode}): {lean}"}
            elif lean.get("verdict") in decided:
                expected_exit = 150 if lean["verdict"] == "empty_init" else 0
                if r.returncode != expected_exit:
                    lean["protocol_error"] = (
                        f"Lean {lean['verdict']} exited {r.returncode}, expected {expected_exit}")
                elif type(stateless) is not bool:
                    lean["protocol_error"] = "Lean census requires a Boolean assumptions_only marker"
                elif stateless != (lean["verdict"] == "no_states"):
                    lean["protocol_error"] = (
                        f"Lean {lean['verdict']} conflicts with census assumptions_only={stateless}")
                elif stateless and type(lean.get("assumptions")) is not bool:
                    lean["protocol_error"] = "Lean no_states requires a Boolean assumptions result"
                elif lean["verdict"] == "safe" and (
                        type(lean.get("distinct")) is not int or lean["distinct"] < 1):
                    lean["protocol_error"] = "Lean safe requires at least one distinct state"
                elif "rejected" in lean:
                    lean["protocol_error"] = f"Lean returned both {lean['verdict']} and rejected"
        except subprocess.TimeoutExpired:
            lean = {"verdict": "unknown", "why": f"over {a.timeout} s"}
        if lean.get("verdict") == "no_states" and "protocol_error" not in lean:
            # Only assumptions: spock checks them and searches nothing.
            lean.update(verdict="safe" if lean["assumptions"] else "unsafe", distinct=0, generated=0, depth=0)
        return job, lean, round(time.time() - t0, 1)

    jobs.sort(key=lambda job: job[0])
    rows = []
    # Lean first, `--jobs` models at once; then spock, one model at a time (it uses every
    # core), on the models Lean decided.
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        verdicts_lean = list(pool.map(lean_verdict, jobs))
    print(f"Lean: {len(jobs)} models in {time.time() - t_start:.0f} s", flush=True)
    for job, lean, seconds in verdicts_lean:
        spec, model, _ = job
        row = {"spec": spec, "model": model, "lean": lean, "seconds": seconds}
        problems = []
        if lean.get("verdict") not in decided:
            row["class"] = "lean_unknown"
        else:
            # A rejected key must never suppress a verdict's protocol error or comparisons.
            engine = engine_reports(spec, model)
            if "protocol_error" in lean:
                problems.append(lean["protocol_error"])
            row["timeouts"] = [mode for mode, rep in engine.items() if rep is None]
            for mode, rep in engine.items():
                if rep is None:
                    continue
                if not rep:
                    problems.append(f"{mode}: spock gave no report")
                    continue
                got = spock_class(rep)
                row[mode] = {k: rep[k] for k in ("outcome", "distinct", "generated", "depth")}
                if got == "refines" and lean["verdict"] != "empty_init":
                    row["refines_stop"] = True
                elif got not in ("safe", "unsafe", "empty_init"):
                    problems.append(f"{mode}: spock {got}")
                elif got != lean["verdict"]:
                    problems.append(f"{mode}: spock {got} ({rep['outcome']['kind']}), Lean {lean['verdict']}")
                elif mode in COUNTED and search_complete(rep) and "symmetry" not in lean.get("ignored", []):
                    if "protocol_error" in lean and not {"distinct", "generated", "depth"} <= lean.keys():
                        continue
                    row["counts_compared"] = True
                    if (rep["distinct"], rep["generated"], rep["depth"]) != (
                            lean["distinct"], lean["generated"], lean["depth"]):
                        problems.append(f"{mode}: spock {rep['distinct']}/{rep['generated']}/{rep['depth']}, "
                                        f"Lean {lean['distinct']}/{lean['generated']}/{lean['depth']} "
                                        "(distinct/generated/depth)")
            if problems:
                # Check reproducibility without discarding the original disagreement.
                again = engine_reports(spec, model)
                lean_again = lean_verdict(job)[1]
                row["rerun_same"] = (lean_again == lean and all(
                    (again[m] is None) == (engine[m] is None) and
                    (again[m] or {}).get(k) == (engine[m] or {}).get(k)
                    for m in MODES for k in ("outcome", "distinct", "generated", "depth")))
                if not row["rerun_same"]:
                    problems.append("not deterministic: a fresh run of spock or Lean answered differently")
                row["class"] = "protocol_error" if "protocol_error" in lean else "disagree"
            elif row["timeouts"]:
                row["class"] = "spock_timeout"
            elif row.get("refines_stop"):
                row["class"] = "partial"
            else:
                row["class"] = "empty_init" if lean["verdict"] == "empty_init" else "agree"
            row["problems"] = problems
        key = f"{spec} {model}"
        if key in allow and row["class"] != "protocol_error":
            row["allowed"] = allow[key]
        rows.append(row)
        tag = row["class"] + (" (allowed)" if "allowed" in row else "")
        print(f"{key}: {tag}" + "".join(f"; {p}" for p in problems)
              + ("" if row["class"] != "lean_unknown" else f"; {lean.get('rejected') or lean.get('why')}")
              + f" [{seconds} s]", flush=True)
    count = collections.Counter(r["class"] for r in rows)
    compared = sum(1 for r in rows if r["class"] == "agree" and r.get("counts_compared"))
    fresh = [r for r in rows if r["class"] == "disagree" and "allowed" not in r]
    stale = [r for r in rows if r["class"] != "disagree" and "allowed" in r]
    summary = {"corpus_models": len(every), "elab_rejects": len(every) - len(lines),
               "models": len(rows), "agree": count["agree"], "disagree": count["disagree"],
               "lean_unknown": count["lean_unknown"], "protocol_error": count["protocol_error"],
               # A timed-out model can also have an observed disagreement.
               "spock_timeout": sum(1 for r in rows if r.get("timeouts")),
               "counts_compared": compared, "counts_not_compared": count["agree"] - compared,
               "partial": count["partial"], "empty_init": count["empty_init"],
               "unsafe_agree": sum(1 for r in rows if r["class"] == "agree" and r["lean"]["verdict"] == "unsafe"),
               "seconds": round(time.time() - t_start)}
    os.makedirs(a.work, exist_ok=True)
    with open(os.path.join(a.work, "verdicts.json"), "w") as out:
        json.dump({"summary": summary, "models": rows}, out, indent=1)
    print(json.dumps(summary))
    for r in stale:
        print(f"listed in {a.allow} but agrees now: {r['spec']} {r['model']}")
    if count["protocol_error"] or fresh or stale or count["agree"] < a.min_agree or not ledger_ok:
        sys.exit(1)

def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest="cmd", required=True)
    sp = sub.add_parser("graphs"); sp.add_argument("graphs", nargs="+"); sp.add_argument("out")
    sp.set_defaults(f=graphs)
    gg = sub.add_parser("geng"); gg.add_argument("pipeline"); gg.add_argument("graphs")
    gg.add_argument("gen"); gg.add_argument("--check", action="store_true"); gg.set_defaults(f=geng)
    s = sub.add_parser("census"); s.add_argument("pipeline"); s.add_argument("ast"); s.add_argument("work")
    s.add_argument("--spock", default="spock")
    s.set_defaults(f=census)
    d = sub.add_parser("diff"); d.add_argument("pipeline"); d.add_argument("ast"); d.add_argument("ir")
    d.add_argument("work"); d.add_argument("--max-states", type=int, default=300)
    d.add_argument("--samples", type=int, default=200); d.add_argument("--timeout", type=int, default=120)
    d.add_argument("--only"); d.add_argument("--allow"); d.add_argument("--spock", default="spock")
    d.add_argument("--refused", help="the ledger of models not compared (ci/elab_refused.txt)")
    d.add_argument("--update-refusals", action="store_true", help="rewrite --refused from this run")
    d.add_argument("--jobs", type=int, default=os.cpu_count())
    d.add_argument("--slow", type=load_slow, default={},
                   help="models to start first; tagged `reachable_only`, diffed without samples")
    d.set_defaults(f=diff)
    m = sub.add_parser("mutants"); m.add_argument("pipeline"); m.add_argument("graph_dump")
    m.add_argument("ir_dump"); m.add_argument("specs"); m.add_argument("ir"); m.add_argument("work")
    m.add_argument("--samples", type=int, default=2000); m.add_argument("--expected")
    m.add_argument("--only"); m.add_argument("--jobs", type=int, default=os.cpu_count())
    m.set_defaults(f=mutants)
    r = sub.add_parser("refines"); r.add_argument("pipeline"); r.add_argument("ast"); r.add_argument("ir")
    r.add_argument("spock"); r.add_argument("expected")
    r.add_argument("--max-states", type=int, default=300); r.set_defaults(f=refines)
    e = sub.add_parser("effects"); e.add_argument("pipeline"); e.add_argument("ast"); e.add_argument("ir")
    e.add_argument("spock"); e.add_argument("expected")
    e.add_argument("--max-states", type=int, default=300); e.add_argument("--samples", type=int, default=200)
    e.set_defaults(f=effects)
    t = sub.add_parser("props"); t.add_argument("pipeline"); t.add_argument("ast")
    t.add_argument("spock"); t.add_argument("expected"); t.add_argument("--spock-bin", required=True)
    t.add_argument("--exporter", required=True)
    t.add_argument("--only", help="investigative subset by source or model substring")
    t.add_argument("--inventory-base", help="also check headline coverage against this git revision")
    t.set_defaults(f=props)
    inv = sub.add_parser("props-inventory")
    mode = inv.add_mutually_exclusive_group(required=True)
    mode.add_argument("--base", dest="inventory_base", help="git revision before the change")
    mode.add_argument("--write", action="store_true", help="refresh the checked-in inventory")
    inv.set_defaults(f=props, expected="ci/props_expected.txt")
    h = sub.add_parser("discipline"); h.add_argument("pipeline"); h.add_argument("graph_dump")
    h.add_argument("spock"); h.add_argument("expected"); h.set_defaults(f=discipline)
    v = sub.add_parser("verdicts"); v.add_argument("pipeline"); v.add_argument("ast")
    v.add_argument("spock_bin"); v.add_argument("work"); v.add_argument("--min-agree", type=int, required=True)
    v.add_argument("--timeout", type=int, default=300); v.add_argument("--allow")
    v.add_argument("--spock", default="spock"); v.add_argument("--only")
    v.add_argument("--jobs", type=int, default=os.cpu_count()); v.add_argument("--models")
    v.add_argument("--refused", help="the ledger of census refusals (ci/elab_refused.txt)")
    v.set_defaults(f=verdicts)
    x = sub.add_parser("trir"); x.add_argument("pipeline"); x.add_argument("graphs"); x.add_argument("ir")
    x.add_argument("work"); x.add_argument("--max-states", type=int, default=300)
    x.add_argument("--samples", type=int, default=200); x.add_argument("--timeout", type=int, default=300)
    x.add_argument("--max-wider", type=int, default=0)
    x.add_argument("--refused", help="the ledger of the translator's refusals (ci/tr_refused*.txt)")
    x.add_argument("--update-refusals", action="store_true", help="rewrite --refused from this run")
    x.set_defaults(f=trir)
    a = p.parse_args()
    a.f(a)

if __name__ == "__main__":
    main()
