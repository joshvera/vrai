"""The committed ledger of the models a differential test does not compare.

A model a diff cannot compare (Lean refuses it, spock has no IR for it, the diff rejects it)
is neither agreement nor disagreement. Counted as neither, a refusal that appears where a
model used to be compared shrinks the diff's coverage without a failure. The ledger names
every model that is not compared today, one per line:

    KEY  # why (informational: not compared)

`check` fails on a model refused that the ledger does not list (a new refusal: fix it, or
add the line in the same change), on a listed model that is compared now (record the
widening: take the line out), and on a listed model the run did not see at all. So the
number of compared models is exact, and a change in it shows in the diff of the ledger.
`--update-refusals` on the callers rewrites the ledger from the run instead.
"""
import os, sys


def load(path):
    """KEY -> reason of the ledger at `path`."""
    out = {}
    for line in open(path):
        key, _, why = line.partition("#")
        key = key.strip()
        if key:
            if key in out:
                sys.exit(f"{path}: {key} listed twice")
            out[key] = why.strip()
    return out


def write(path, refused, header):
    with open(path, "w") as f:
        for h in header:
            f.write(f"# {h}\n")
        for key in sorted(refused):
            why = " ".join(refused[key].split())[:160]
            f.write(f"{key}  # {why}\n" if why else f"{key}\n")


def check(path, refused, compared, update=False, header=()):
    """Holds the run's refusals (KEY -> reason) and compared KEYs against the ledger at
    `path`. Prints the counts and every difference; returns whether the run matches."""
    total = len(refused) + len(compared)
    share = f"{100 * len(compared) / total:.1f}%" if total else "-"
    print(f"compared {len(compared)} of {total} models ({share}); not compared {len(refused)}")
    if update:
        write(path, refused, header)
        print(f"wrote {len(refused)} refusals to {path}")
        return True
    listed = load(path) if os.path.exists(path) else {}
    name = os.path.basename(path)
    bad = []
    for key in sorted(set(refused) - set(listed)):
        bad.append(f"NEW REFUSAL {key}: {refused[key][:200]} (fix it, or list it in {name})")
    for key in sorted(set(listed) & set(compared)):
        bad.append(f"NOW COMPARED {key}: take it off {name}")
    for key in sorted(set(listed) - set(refused) - set(compared)):
        bad.append(f"GONE {key}: the run did not see it; take it off {name}")
    for line in bad:
        print(line)
    if not bad:
        print(f"refusals match {name} ({len(listed)} listed)")
    return not bad
