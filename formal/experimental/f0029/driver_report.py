"""Observe the experimental CLI contract. Only the installed verifier checks proofs."""

import json
import re

from driver import distinct, require


def report_for(stdout: bytes, exit_code: int, entry: str, model: str, requested: str) -> dict:
    result = json.loads(stdout, object_pairs_hook=distinct)
    verdicts = {0: "certified", 1: "certified_violation", 15: "incomplete", 150: "evidence_failure"}
    require(type(result["exit"]) is int and exit_code == result["exit"] and exit_code in verdicts
            and result["verdict"] == verdicts[exit_code], "exit and verdict disagree")
    require(result["policy"] == "proof_only" and result["requested_strategy"] == requested,
            "unexpected policy or strategy request")
    if exit_code == 150:
        require(result.get("evidence") is None and result.get("artifact") is None and result.get("error"),
                "invalid evidence failure")
        return result

    report = result["evidence"]
    identity = report["identity"]
    require(report["schema"] == "vrai.evidence-report/2" and report["engine"] == "not_run"
            and report["scope"] == "surface_and_core" and report["policy"] == "proof_only",
            "expected engine-free Surface and core report")
    require(identity["model"] == dict(entry=entry, binding=dict(model=model, bindings={}))
            and identity["invocation"] == result["invocation"]
            and identity["certification"]["strategy"] == result["strategy"]
            and (requested == "auto" or requested == result["strategy"]), "wrong certification subject")
    conclusion = report["conclusion"]
    status = conclusion["status"]
    if exit_code == 15:
        require(status in ("unsupported", "inconclusive") and
                conclusion.get("reason" if status == "unsupported" else "obligation"),
                "missing refusal or open obligation")
        require(all(report[field] is None for field in ("receipt", "method", "verifier"))
                and result.get("verification") is None and result["artifact"] is None,
                "incomplete report carries certification evidence")
        return result

    if exit_code == 0:
        require(status == "safe" and report["method"] == {
            "finite": "finite_closure", "inductive": "induction", "parametric": "parametric_induction"
        }[result["strategy"]], "wrong safety method or conclusion")
    else:
        require(status in ("violation", "required_violation") and report["method"] == "replay"
                and conclusion["origin"] == identity["model"], "expected replay on selected model")
    require(report["verifier"] == "stock_lean_kernel" and isinstance(report["receipt"], str)
            and re.fullmatch("[0-9a-f]{64}", report["receipt"]) is not None
            and isinstance(result["verification"], list) and result["verification"]
            and isinstance(result["artifact"], dict) and result["artifact"], "missing kernel evidence")
    return result
