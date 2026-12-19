"""Reconstruct G2's fixed-instance verifier packet from captured CLI output."""

import json
import math

from driver import check_request, digest, encode, finite, require


def assumptions(surface: dict, selection: str) -> list[str]:
    # Only the unbased, inline G2 projection. G1's successful inventory
    # check requires each assumption to name a top-level function.
    entry = next((f for f in surface["files"] if f["path"] == surface["entry"]), None)
    require(entry is not None, "missing entry unit")
    models = [i["Model"] for i in entry["ast"]["items"]
              if "Model" in i and i["Model"]["name"]["text"] == selection]
    require(len(models) == 1 and models[0]["base"] is None, "expected one inline model")
    settings = [e["Set"]["value"] for e in models[0]["entries"]
                if "Set" in e and e["Set"]["key"]["text"] == "assumptions"]
    if not settings:
        return []
    require(len(settings) == 1, "duplicate assumptions")
    refs = settings[0]["kind"].get("Seq", settings)
    return ["::".join(s["text"] for s in r["kind"]["Path"]["segments"]) for r in refs]


def verify_report(result: dict) -> int:
    """Check internal consistency only. A digest cannot authenticate the producer."""
    phases = result["verification"]
    mandatory = [r["subject"] for r in result["evidence"]["mandatory"]]
    expected_phase = "FilteredVerify" if "constraints" in mandatory else "FiniteVerify"
    require(len(phases) == 1 and phases[0]["phase"] == expected_phase, "wrong verifier phases")
    phase = phases[0]
    peak, wall = phase["peak_bytes"], phase["wall"]
    require(set(phase) == {"phase", "wall", "peak_bytes"}
            and type(peak) is int and 0 < peak <= 16384 * 2**20
            and type(wall) in (float, int) and math.isfinite(wall) and wall > 0,
            "invalid verifier measurements")
    report, artifact = result["evidence"], result["artifact"]
    requests = [r["subject"] for r in report["claims"]]
    surface = artifact["surface"]
    request = dict(identity=report["identity"], surface=surface, domain=report["domain"],
                   limits=result["limits"], requests=requests, mandatory=mandatory,
                   assumptions=assumptions(surface, artifact["selection"]), inductive=[])
    check_request(request)
    require(all(r["resolution"] == "resolved" for r in requests), "unresolved verified request")
    # serde_json::to_vec on a Value sorts object keys and emits UTF-8.
    packet = json.dumps(dict(artifact=artifact, request=request), sort_keys=True,
                        ensure_ascii=False, separators=(",", ":"), allow_nan=False).encode()
    require(digest(packet) == report["receipt"], "receipt does not bind verifier packet")
    expected = finite(request, artifact)
    require(encode(expected) == encode(report["conclusion"]), "conclusion disagrees with evidence")
    if expected["status"] == "safe":
        require(isinstance(artifact["evidence"]["closure"]["states"], list), "invalid closure")
        return peak
    failure = expected.get("failure")
    refuted = "type_checks" if failure == "generated" else "deadlock" if failure == "deadlock" else None
    require(refuted is None or refuted in mandatory, "unrequested mandatory failure")
    for row in report["claims"] + report["mandatory"]:
        subject = row["subject"]
        failed = (subject["key"] == expected.get("key") if isinstance(subject, dict)
                  else subject == refuted)
        outcome = (dict(status="refuted") if failed else
                   dict(status="unchecked", why=dict(reason="stopped_at_failure")))
        require(row == dict(subject=subject, **outcome), "incorrect replay accounting")
    return peak
