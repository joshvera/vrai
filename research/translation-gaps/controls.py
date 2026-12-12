"""Delete one real observation at a time. Require a specific diagnostic."""
from gaps import directory, inputs, joined, require


def main():
    d = directory()
    census, lower, ledger = inputs(d)
    rows = joined(d, census, lower, ledger)
    accepted = next(r for r in census if r.get("ok") is True and r["translated"])
    model = accepted["spec"] + " " + accepted["model"]
    prop = next(k for k in ledger if k[0] == model and k[1].startswith("temporal ")
                and rows[model]["requests"][k[1]]["error"] is None)
    result = next(r for r in lower["models"] if r["proved"]["checked"])
    exception = next(r for r in lower["models"] if r["class"] == "differ")
    tests = [
        (model + ": model settings differ", census, lower,
         {**ledger, (model, "model"): ("run stale", "", "")}),
        ("spike exceptions: missing", census, dict(lower, models=[
            dict(r, **{"class": "match"}) if r == exception else r
            for r in lower["models"]]), ledger),
        ("Lean models: missing", [r for r in census if r != accepted], lower, ledger),
        ("property ledger: missing", census, lower, {k: v for k,v in ledger.items() if k != prop}),
        ("lowering: missing", census, dict(lower, models=[r for r in lower["models"] if r != result]), ledger),
        ("F0020 proved: missing", census, dict(lower, models=[
            dict(r, proved=dict(r["proved"], checked=False)) if r == result else r
            for r in lower["models"]]), ledger),
    ]
    passed = 0
    for label, observations, checks, requests in tests:
        try:
            joined(d, observations, checks, requests)
        except ValueError as error:
            require(str(error).startswith(label), f"wrong failure: {error}")
            print("detected", error)
            passed += 1
        else:
            print("MISSED", label)
    require(passed == len(tests) > 0, f"detected {passed}/{len(tests)} omissions")


if __name__ == "__main__":
    main()
