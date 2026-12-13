"""Exact schemas for the pinned Pipeline's detailed census and props reports."""

import json
from dataclasses import dataclass
from typing import Literal

Subject = str | tuple[str, ...]
Translation = tuple[Literal["translated"]] | tuple[Literal["refused"], str]
TRANSLATED = ("translated",)
IGNORED = frozenset((
    "properties", "fairness", "symmetry", "expect", "inductive", "rankings",
    "hidden", "inputs", "environment", "log", "view", "refines",
))
NAMED_CLAIMS = frozenset(("invariant", "step_property", "temporal"))
CHECK_VERDICTS = frozenset(("holds", "not shown", "not a checked shape"))
CHECK_BLOCKERS = frozenset((
    "fairness not modelled", "constraints not supported", "initial conditions not shown",
    "reachable states not covered", "machine closure not shown", "safety not shown",
))


class CheckError(ValueError):
    def __init__(self, subject: Subject, error: str, **details: object):
        super().__init__(error)
        self.subject = subject
        self.details = details


def require(condition: bool, subject: Subject, explanation: str) -> None:
    if not condition:
        raise CheckError(subject, f"{subject}: {explanation}")


def read_json(text: str, subject: Subject):
    def object_from_pairs(pairs):
        value = {}
        for key, item in pairs:
            require(key not in value, subject, f"duplicate JSON field {key!r}")
            value[key] = item
        return value

    try:
        return json.loads(text, object_pairs_hook=object_from_pairs)
    except json.JSONDecodeError as error:
        raise CheckError(subject, f"{subject}: invalid JSON ({error.msg})") from error


def record(value, subject: Subject, **fields):
    require(type(value) is dict, subject, "expected an object")
    missing = sorted(fields.keys() - value.keys())
    unexpected = sorted(value.keys() - fields.keys())
    if missing or unexpected:
        raise CheckError(subject, f"{subject}: missing keys {missing!r}, unexpected keys {unexpected!r}",
                         missing=missing, unexpected=unexpected)
    for name, kind in fields.items():
        item = value[name]
        require(type(item) is kind, subject, f"field {name!r} must be {kind.__name__}, got {item!r}")
        if kind is int:
            require(item >= 0, subject, f"field {name!r} must be nonnegative")
    return value


def strings(values, subject: Subject, allowed: frozenset[str] | None = None) -> None:
    for value in values:
        require(type(value) is str and bool(value), subject, f"expected a nonempty string, got {value!r}")
        if allowed is not None and value not in allowed:
            raise CheckError(subject, f"{subject}: unknown value {value!r}", unknown=value)
    require(len(set(values)) == len(values), subject, "duplicate values")


def refusal(diagnostic: object, subject: Subject) -> tuple[Literal["refused"], str]:
    require(type(diagnostic) is str, subject, f"expected a string refusal diagnostic, got {diagnostic!r}")
    require(bool(diagnostic), subject, "empty refusal diagnostic")
    return ("refused", diagnostic)


def inventory_row(row, label: str):
    subject = (label, "inventory row")
    if "error" in row:
        record(row, subject, entry=str, error=str)
        raise CheckError(subject, f"{row['entry']}: exporter refused: {row['error']}")
    entry = record(row, subject, entry=str, declared=list, laws=list, requests=list)["entry"]
    strings(row["declared"], (label, entry, "declared models"))
    model_names = []
    for model in row["requests"]:
        record(model, (label, entry, "request row"), model=str, claims=list, bindings=list,
               constrained=bool, fairness=bool)
        model_names.append(model["model"])
        subject = (label, entry, model["model"])
        for span in model["bindings"]:
            require(type(span) is list and len(span) == 2
                    and all(type(n) is int for n in span) and 0 <= span[0] <= span[1],
                    (*subject, "binding"), f"invalid byte span {span!r}")
        temporal_index = 0
        for claim in model["claims"]:
            claim_subject = (*subject, "claim")
            require(type(claim) is dict, claim_subject, "expected an object")
            kind = claim.get("kind")
            require(type(kind) is str and (kind in NAMED_CLAIMS or kind == "refinement"),
                    claim_subject, f"unknown claim kind {kind!r}")
            if kind == "temporal":
                temporal_index += 1
            base = dict(kind=str, name=str, file=str, offset=int)
            if kind == "refinement":
                record(claim, claim_subject, **base, index=int)
            elif kind == "temporal" and "inline" in claim:
                record(claim, claim_subject, **base, alias=str, inline=bool)
                inline_name = f"property {temporal_index}"
                require(claim["inline"] and claim["name"] == claim["alias"] == inline_name
                        and claim["file"] == entry,
                        (*claim_subject, claim["name"]),
                        f"inline claim must use name and alias {inline_name!r} from {entry!r}")
            else:
                record(claim, claim_subject, **base, alias=str)
    strings(model_names, (label, entry, "requested models"))
    for law in row["laws"]:
        subject = (label, entry, "law")
        record(law, subject, included=list, name=str, alias=str, offset=int)
        strings(law["included"], subject, frozenset(model_names))
    return row


@dataclass(frozen=True)
class CensusModel:
    fairness: int
    ignored: frozenset[str]
    dispositions: dict[str, Translation]


def census_model(row, requests: dict, label: str) -> tuple[tuple[str, str], CensusModel]:
    subject = (label, "model row")
    if type(row.get("spec")) is str and type(row.get("model")) is str:
        subject = (label, row["spec"], row["model"], "model row")
    if row.get("ok") is False:
        record(row, subject, spec=str, model=str, ok=bool, error=str)
        raise CheckError(subject, f"{row['spec']} {row['model']}: translator refused: {row['error']}")
    record(row, subject, spec=str, model=str, ok=bool, fairness=int, ignored=list,
           translated=list, unsupported=list)
    path, model = row["spec"], row["model"]
    subject = (label, path, model)
    strings(row["ignored"], (*subject, "ignored settings"), IGNORED)
    strings(row["translated"], (*subject, "translated aliases"))
    request = requests.get((path, model))
    require(request is not None, subject, "no matching request row")
    aliases = {}
    for claim in request["claims"]:
        if claim["kind"] == "temporal":
            alias = claim["alias"]
            require(alias not in aliases, subject, f"duplicate temporal alias {alias!r}")
            aliases[alias] = claim["name"]

    def name_of(alias: str) -> str:
        require(alias in aliases, (*subject, "translation dispositions"), f"unknown alias {alias!r}")
        return aliases[alias]

    dispositions = {}
    for alias in row["translated"]:
        name = name_of(alias)
        require(name not in dispositions, (*subject, "translation dispositions"), f"duplicate property {name!r}")
        dispositions[name] = TRANSLATED
    for item in row["unsupported"]:
        require(type(item) is list and len(item) == 2 and type(item[0]) is str,
                (*subject, "translation dispositions"), f"expected [alias, diagnostic], got {item!r}")
        name = name_of(item[0])
        require(name not in dispositions, (*subject, "translation dispositions"), f"duplicate property {name!r}")
        dispositions[name] = refusal(item[1], (path, model, name, "refusal diagnostic"))
    ignored = frozenset(row["ignored"])
    properties_ignored = "properties" in ignored
    require(not row["unsupported"] or properties_ignored, (*subject, "ignored properties"),
            "refusals require the properties marker")
    require(not properties_ignored or bool(row["unsupported"]) or "fairness" in ignored,
            (*subject, "ignored properties"), "properties marker requires a property or fairness refusal")
    return (path, model), CensusModel(row["fairness"], ignored, dispositions)


@dataclass(frozen=True)
class PropertyCheck:
    model: str
    states: int
    ok: bool
    property: str
    verdict: str
    blocker: str | None


def property_check(report, path: str) -> PropertyCheck:
    subject = (path, "checker report")
    require(type(report) is dict, subject, "expected an object")
    for failed in ("rejected", "search"):
        if failed in report:
            record(report, subject, **{failed: str})
            raise CheckError(subject, f"{subject}: {failed}: {report[failed]}")
    base = dict(model=str, states=int, ok=bool, properties=list)
    if "why" in report:
        record(report, subject, **base, why=str)
        require(report["why"] in CHECK_BLOCKERS, subject, f"unknown checking blocker {report['why']!r}")
        require(not report["ok"], subject, "successful check has a blocker")
    else:
        record(report, subject, **base)
    require(report["states"] > 0, subject, "checker did not reach a state")
    require(len(report["properties"]) == 1, subject, "expected one checked property")
    [prop] = report["properties"]
    record(prop, (*subject, "property"), property=str, verdict=str)
    verdict = prop["verdict"]
    prefix, separator, diagnostic = verdict.partition(": ")
    refused = prefix == "not modelled" and bool(separator) and bool(diagnostic)
    require(verdict in CHECK_VERDICTS or refused,
            subject, f"unknown checking verdict {verdict!r}")
    require(not report["ok"] or verdict == "holds", subject, "successful check has a non-holding verdict")
    if report.get("why") in CHECK_BLOCKERS - {"safety not shown"}:
        require(refused or verdict == "not shown", subject, "verdict contradicts the checking blocker")
    return PropertyCheck(report["model"], report["states"], report["ok"], prop["property"], verdict, report.get("why"))
