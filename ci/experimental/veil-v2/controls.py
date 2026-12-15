"""Offline regression cases. Never issue a verification receipt from synthetic logs."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gate import AUDIT, HERE, NEW, OLD, PINS, build, checked, compiler, pins, reports

count = 0


def reject(name, reason, f, *args):
    global count
    try:
        f(*args)
    except ValueError as e:
        if reason not in str(e):
            raise AssertionError((name, reason, str(e))) from e
        count += 1
        print("REFUSED", name)
        return
    raise AssertionError("incorrectly accepted " + name)


manifest = Path(sys.argv[1]).read_bytes()
pins(manifest, PINS["git"])
checked(HERE/"AuditV2.lean", AUDIT)
reject("wrong audit", "digest mismatch", checked, HERE/"roots.txt", AUDIT)
reject("lock changed", "wrong manifest", pins, manifest+b" ", PINS["git"])
for package in PINS["git"]:
    reject("wrong revision "+package, "checkout pins", pins, manifest,
           {**PINS["git"], package: "0"*40})
reject("missing checkout", "checkout pins", pins, manifest,
       {k:v for k,v in PINS["git"].items() if k != "veil"})
reject("injected checkout", "checkout pins", pins, manifest, {**PINS["git"], "extra": "1"*40})
rev = "d"*40
version = f"Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit {rev}, Release)\n"
if compiler(version) != rev:
    raise AssertionError("compiler")
reject("wrong compiler", "wrong compiler", compiler, version.replace("35","36"))
reject("wrong patch version", "wrong compiler", compiler, version.replace("35.0","35.01"))

footer = "Build completed successfully (82 jobs).\n"
a = "[Classical.choice, Quot.sound, propext]"
prefix = "info: InteropVeil.lean:489:0: "
def row(n):
    return f"'{n}' depends on axioms: {a}\n"


def log(names):
    return ("✔ [80/82] Built InteropVeil\n" +
            "".join(prefix+row(n) for n in names).replace("depends on axioms: "+a,
                         "does not depend on any axioms", 1)+footer).encode()


base = log(OLD)
head = log(OLD+NEW).replace(b":489:0:", b":623:0:")
passes = [f"PASS {n} [propext, Classical.choice, Quot.sound]\n" for n in NEW]
prints = [row(n).replace(", ", ",\n ") for n in NEW]
exact = "".join(passes+prints)
parent = reports(base, 0, "parent")
candidate = reports(head, 0, "candidate", parent)
audit = reports(exact.encode(), 0, "audit", candidate)
if (len(parent),len(candidate),len(audit)) != (63,67,4):
    raise AssertionError("wrong positive inventory")
print("SYNTHETIC accepted 63 / 67 / 4 paired rows including wraps, permutations and no-axiom row")
reject("parent only success footer", "wrong parent roots", reports, footer.encode(), 0, "parent")
reject("parent missing", "wrong parent roots", reports, log(OLD[1:]), 0, "parent")
reject("parent swapped", "wrong parent roots", reports, head, 0, "parent")
reject("nonzero status despite complete log", "process exited", reports, head, 1, "candidate", parent)
reject("no baseline", "missing preceding", reports, head, 0, "candidate")
reject("baseline replay", "wrong candidate roots", reports, base, 0, "candidate", parent)
reject("legacy dropped", "wrong candidate roots", reports, log(OLD[1:]+NEW), 0, "candidate", parent)
reject("legacy drift", "parent dependencies changed", reports,
       head.replace(a.encode(),b"[propext]",1), 0, "candidate", parent)
reject("duplicate legacy", "duplicate", reports, log(OLD+OLD[:1]+NEW), 0, "candidate", parent)
reject("unexpected root", "wrong candidate roots", reports,
       log(OLD+NEW+("InteropVeil.Extra",)), 0, "candidate", parent)
reject("no footer", "footer", reports, head[:-len(footer)], 0, "candidate", parent)
reject("empty prerequisites", "empty", build, b"", 0)
reject("V1 nonzero", "process exited", build, footer.encode(), 1)
reject("V1 logged failure", "error or admission", build, b"error: failure\n"+footer.encode(), 0)
reject("bad namespace axiom", "unexpected axioms", reports,
       head.replace(a.encode(), b"[propext, solverVC]",1), 0, "candidate", parent)
reject("fake quoted success", "malformed", reports,
       head.replace(prefix.replace("489","623").encode(),b"alleged: ",1), 0, "candidate", parent)
for i,n in enumerate(NEW):
    reject("build missing "+n,"wrong candidate roots",reports,log(OLD+NEW[:i]+NEW[i+1:]),0,"candidate",parent)
    for idx,text in enumerate((passes[i],prints[i])):
        reject("exact missing "+str(idx)+" "+n,"missing or extra",reports,
               exact.replace(text,"").encode(),0,"audit",candidate)
        reject("exact duplicate "+str(idx)+" "+n,"duplicate",reports,
               (exact+text).encode(),0,"audit",candidate)

for name, reason, text in [
    ("sorry", "error or admission", "warning: declaration uses 'sorry'\n"+exact),
    ("error despite zero exit", "error or admission", exact+"error(lean.bad): bad type\n"),
    ("transitive axiom", "unexpected axioms", exact.replace("Quot.sound","extra.VC")),
    ("duplicate axiom", "unexpected axioms", exact.replace("Quot.sound","propext")),
    ("mismatched deps", "PASS and printed", exact.replace("propext, ","",1)),
    ("mismatched build", "build and exact", exact.replace("Quot.sound,","").replace(", Quot.sound","")),
    ("extra status", "malformed", exact+"all checks passed\n"),
    ("partial name", "missing or extra", exact.replace(NEW[0],NEW[0]+"x")),
    ("missing LF", "truncated", exact[:-1]),
    ("unfinished list", "truncated", exact[:-2]+"\n"),
    ("success word alone", "malformed", "PASS\n"),
    ("hidden carriage return", "nonplain", exact+"\r\n"),
    ("colored status", "nonplain", "\033[32m"+exact),
]:
    reject(name,reason,reports,text.encode(),0,"audit",candidate)
reject("audit nonzero","process exited",reports,exact.encode(),137,"audit",candidate)
reject("audit without candidate","wrong candidate inventory",reports,exact.encode(),0,"audit",parent)
reject("duplicated footer","duplicate Lake footer",reports,head+footer.encode(),0,"candidate",parent)
reject("crossed audit file","malformed",reports,head.replace(b"InteropVeil.lean",b"AuditV2.lean"),0,"candidate",parent)
reject("crossed build file","malformed",reports,(prefix+exact).encode(),0,"audit",candidate)
reject("conflicting status","error or admission",reports,b"FAIL Controls\n"+head,0,"candidate",parent)
reject("replayed failure","error or admission",reports,b"Some required targets logged failures:\n"+head,0,"candidate",parent)
reject("unexpected PASS in build","malformed",reports,passes[0].encode()+head,0,"candidate",parent)
reject("duplicate new root in build","duplicate",reports,log(OLD+NEW+NEW[:1]),0,"candidate",parent)
reject("unmatched diagnostic","error or admission",reports,b"error: bad proof\n"+head,0,"candidate",parent)
reject("partial results","wrong candidate roots",reports,log(NEW),0,"candidate",parent)
reject("axiom no allowlist","unexpected axioms",reports,
       head.replace(a.encode(),b"[propext, Classical.choice, Quot.sound, other]",1),0,"candidate",parent)

if count != 79:
    raise AssertionError("incomplete control inventory")

for stage, raw, previous, origin in [
    ("parent", base, None, prefix.encode()),
    ("candidate", head, parent, prefix.replace("489", "623").encode()),
]:
    for replacement in [b"", b"info: .lake/packages/other/InteropVeil.lean:1:0: ",
                        b"info: other/InteropVeil.lean:623:0: ", b"info: /InteropVeil.lean:623:0: "]:
        reject(stage+" origin", "malformed build origin", reports,
               raw.replace(origin, replacement, 1), 0, stage, previous)
    for separator in (b",", b",\t", b",  "):
        reject(stage+" spacing", "matrix axiom spacing", reports,
               raw.replace(b", ", separator, 1), 0, stage, previous)

if count != 93:
    raise AssertionError("incomplete origin or spacing controls")
print("SYNTHETIC negative controls passed:", count)
