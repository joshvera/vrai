"""Recount the #440 projection independently of certification results."""

from collections import Counter
import csv
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess

from driver import digest, require

ROOT = Path(__file__).resolve().parents[3]
PIN = "8fa28feb63178f2a4ad68dd500343afe10a7ba20"
LIST = ROOT / "docs/research/f0029-g2-cohort.tsv"
INDEX = ROOT / "research/translation-gaps/inventory.jsonl"
Key = tuple[str, str]


@dataclass(frozen=True)
class Case:
    entry: str
    model: str
    batch: str
    family: str
    invariants: tuple[str, ...]
    mandatory: tuple[str, ...]


def manifest() -> dict[Key, tuple[str, str]]:
    with LIST.open() as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    members = {(r["entry"], r["model"]): (r["batch"], r["family"]) for r in rows}
    require(len(rows) == len(members) == 42, "missing or duplicate G2 selection")
    require(Counter(b for b, _ in members.values()) == {"M4a": 26, "G2": 16}, "wrong split")
    return members


def projection(model: dict) -> tuple[str, str] | None:
    entries = model["entries"]
    if model["base"] is not None or any(set(e) - {"Set", "Atoms", "Const"} for e in entries):
        return None
    consts = [e["Const"]["value"]["kind"] for e in entries if "Const" in e]
    if not consts and not any("Atoms" in e for e in entries):
        return None
    settings = [e["Set"] for e in entries if "Set" in e]
    keys = [s["key"]["text"] for s in settings]
    optional = ("assumptions", "constraints", "invariants", "deadlock")
    if keys != ["init", "next", *(k for k in optional if k in keys)]:
        return None
    for setting in settings:
        key = setting["key"]["text"]
        if key == "deadlock":
            continue
        value = setting["value"]
        if key in ("init", "next") and "Path" not in value["kind"]:
            return None
        if not all("Path" in ref["kind"] for ref in value["kind"].get("Seq", [value])):
            return None
    family = "constants" if consts else "atoms"
    if "assumptions" in keys:
        family += "+assumptions"
    # The narrower literal column only labels prior membership. It never
    # excludes general values, including variants, nested sets and maps.
    old = all("Int" in v or ("Set" in v and all("Path" in x["kind"] for x in v["Set"]))
              for v in consts)
    return ("M4a" if old else "G2", family)


def selected(entry: str, model: dict, batch: str, family: str) -> Case:
    values = {e["Set"]["key"]["text"]: e["Set"]["value"]["kind"]
              for e in model["entries"] if "Set" in e}
    refs = values.get("invariants", {"Seq": []})["Seq"]
    names = tuple("::".join(s["text"] for s in ref["kind"]["Path"]["segments"]) for ref in refs)
    mandatory = ["initialization", "type_checks"]
    if values.get("deadlock", {"Bool": True})["Bool"]:
        mandatory.append("deadlock")
    for key in ("assumptions", "constraints"):
        if key in values and values[key].get("Seq", True):
            mandatory.append(key)
    return Case(entry, model["name"]["text"], batch, family, names, tuple(sorted(mandatory)))


def git(*args: str) -> bytes:
    return subprocess.check_output(["git", "--no-replace-objects", *args], cwd=ROOT)


def census(dump: Path, folder: Path, version: str) -> tuple[list[Case], dict]:
    """Use immutable source snapshots for both the recount and CLI calls."""
    revision = PIN if version == "pinned" else git("rev-parse", "HEAD").decode().strip()
    archive = git("archive", revision, "spock/specs", "spock/examples")
    subprocess.run(["tar", "-xf", "-"], input=archive, cwd=folder, check=True)
    root = folder / "spock"
    entries = sorted(str(p.relative_to(root)) for p in root.rglob("*.spock"))
    env = os.environ.copy()
    env.pop("VRAI_CAPTURE", None)  # Infer each original corpus root for the recount.
    lines = subprocess.check_output([dump, *entries], env=env, cwd=root).splitlines()
    members = manifest()
    hits = {}
    identities = set()
    for entry, line in zip(entries, lines, strict=True):
        g = json.loads(line)
        require(g["entry"] == entry and "error" not in g and g["files"][0]["path"] == entry,
                f"wrong or unreadable entry {entry}: {g.get('error')}")
        for name in g["models"]:
            require((entry, name) not in identities, f"duplicate {entry} {name}")
            identities.add((entry, name))
        for item in g["files"][0]["ast"]["items"]:
            if "Model" not in item or not (group := projection(item["Model"])):
                continue
            key = entry, item["Model"]["name"]["text"]
            require(key in identities and key not in hits, f"ambiguous projection {key}")
            hits[key] = selected(entry, item["Model"], *group)
    extra = sorted(hits.keys() - members.keys())
    if version == "pinned":
        index = [json.loads(line)["model"] for line in INDEX.read_text().splitlines()[1:]]
        require(len(identities) == len(index) == 264 and
                {" ".join(k) for k in identities} == set(index), "pinned identities changed")
        require(not extra, f"missing from frozen list: {extra}")
    for key, group in members.items():
        require(key in hits and (hits[key].batch, hits[key].family) == group,
                f"missing or changed projected case {key}")
    cases = [hits[key] for key in members]
    return cases, dict(corpus=version, source_revision=revision, entries=len(entries),
                       identities=len(identities), outside=sorted(identities - members.keys()),
                       extra_projected=extra, manifest_sha256=digest(LIST.read_bytes()),
                       selected=len(cases), invariants=sum(len(c.invariants) for c in cases),
                       families=Counter(c.family for c in cases))
