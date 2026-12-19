"""Surface copies and untrusted, chronological data for the #557 integer controls."""

import json
from pathlib import Path
import sys


def replace_once(text: str, old: str, new: str) -> str:
    if text.count(old) != 1:
        raise ValueError(f"expected one occurrence of {old!r}")
    return text.replace(old, new)


def fixtures(source: Path, out: Path) -> None:
    text = source.read_text()
    marker = "    fn terminated(self) -> Bool {"
    extra = """    fn phases(self) -> Bool {
        all p: Proc {
            (self.pc[p] == Read ==> self.x == 0)
                && (self.pc[p] == Write ==> self.reg[p] == 0)
        }
    }

"""
    strengthened = replace_once(text, marker, extra + marker)
    selection, sep, model = strengthened.partition("model one_proc {")
    strengthened = selection + sep + replace_once(
        model, "[State::no_lost_update]", "[State::no_lost_update, State::phases]"
    )
    # A path through the right-nested sum, ending in the nullary payload.
    read, write, done = [False], [True, False], [True, True]
    original = [["State", "no_lost_update"]]
    high = 2**63 - 1
    for name, register in [("strong", 0), ("disabled", high), ("negative", -1), ("minimum", -(2**63))]:
        variant = replace_once(strengthened, "-> 0 for p:", f"-> {register} for p:")
        (out / f"{name}.spock").write_text(variant)
        (out / f"{name}.json").write_text(json.dumps({
            "requests": original + [["State", "phases"]],
            "start": [0, read, register], "after": [0, write, 0], "rows": [],
        }))
    overflow = replace_once(text, "-> 0 for p:", f"-> {high} for p:")
    (out / "overflow.spock").write_text(replace_once(overflow, "-> Read for p:", "-> Write for p:"))
    (out / "overflow.json").write_text(json.dumps({
        "requests": original, "start": [0, write, high], "rows": [],
    }))
    (out / "weak.json").write_text(json.dumps({
        "requests": original, "start": [0, read, 0], "after": [0, write, 0],
        "rows": [[0, write, 1], [2, done, 1]],
    }))
    both = [
        [0, read, read, 0, 0], [0, read, write, 0, 0], [0, write, write, 0, 0],
        [1, write, done, 0, 0], [1, done, done, 0, 0],
    ]
    (out / "two.json").write_text(json.dumps({
        "requests": original, "start": both[0], "rows": both,
    }))


if __name__ == "__main__":
    fixtures(Path(sys.argv[1]), Path(sys.argv[2]))
