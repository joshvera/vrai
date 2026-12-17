"""The property join uses the source identity even when results arrive out of order."""
from pathlib import Path
import unittest

from props import Model, lean_results, lean_rows


class InlineIdentity(unittest.TestCase):
    aliases = {
        "property 1@12": {"inline": True, "name": "property 1", "offset": 12},
        "named": {},
        "property 3@54": {"inline": True, "name": "property 3", "offset": 54},
    }

    def test_reordered_distinct_refusals(self):
        answers = [("property 3@54", "third"), ("named", None), ("property 1@12", "first")]
        self.assertEqual(lean_rows("model", self.aliases, answers), dict(answers))

    def test_refusals_follow_the_expression_even_when_only_the_keys_move(self):
        claims = {key: dict(q, alias=key, kind="temporal", error=reason)
                  for (key, q), reason in zip(self.aliases.items(), ["first", None, "third"])}
        model = Model("test.spock", "mixed", Path("graph"), "", claims,
                      dict(ok=True, ignored=[], constrained=False), {})
        rows = [dict(property="property 3@54", verdict="not modelled: third"),
                dict(property="named", verdict="holds"),
                dict(property="property 1@12", verdict="not modelled: first")]
        report = (1, dict(model="mixed", ok=False, properties=rows))
        self.assertEqual(lean_results(model, report), ("open", {
            "property 1@12": "unsupported:first", "named": "established",
            "property 3@54": "unsupported:third"}))

        # Now the reasons are in request order but bound to the wrong expressions.
        # A positional zip would accept every row, even the two false attributions.
        rows[0]["verdict"], rows[2]["verdict"] = rows[2]["verdict"], rows[0]["verdict"]
        with self.assertRaisesRegex(ValueError, "property 1@12: expected first"):
            lean_results(model, report)

    def test_anonymous_substituted_and_duplicate_refusals(self):
        for first, last in [("?", "?"), ("property 1@54", "property 3@12"),
                            ("property 1@12", "property 1@12")]:
            with self.subTest(first=first, last=last), self.assertRaises(ValueError):
                lean_rows("model", self.aliases, [(first, "third"), ("named", None), (last, "first")])
