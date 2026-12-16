"""The property join uses the source identity even when results arrive out of order."""
import unittest

from props import lean_rows


class InlineIdentity(unittest.TestCase):
    aliases = {
        "property 1@12": {"inline": True, "name": "property 1", "offset": 12},
        "named": {},
        "property 3@54": {"inline": True, "name": "property 3", "offset": 54},
    }

    def test_reordered_distinct_refusals(self):
        answers = [("property 3@54", "third"), ("named", None), ("property 1@12", "first")]
        self.assertEqual(lean_rows("model", self.aliases, answers), dict(answers))

    def test_anonymous_substituted_and_duplicate_refusals(self):
        for first, last in [("?", "?"), ("property 1@54", "property 3@12"),
                            ("property 1@12", "property 1@12")]:
            with self.subTest(first=first, last=last), self.assertRaises(ValueError):
                lean_rows("model", self.aliases, [(first, "third"), ("named", None), (last, "first")])
