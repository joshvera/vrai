import unittest

from dispatch import SCHEMES, flags, record, validate_selection


class DispatchTest(unittest.TestCase):
    def test_unknown_policy_cannot_inherit_default(self) -> None:
        with self.assertRaisesRegex(ValueError, "unsupported policy"):
            flags("S60")

    def test_uniform_wins_a_calibrated_tie(self) -> None:
        scores = {scheme: {"min": 1, "sum": 1} for scheme in SCHEMES}
        validate_selection(dict(scheme="uniform", goals=1, weights={}, scores=scores))

    def test_plain_uniform_is_not_w60(self) -> None:
        with self.assertRaisesRegex(ValueError, "missing W60 calibration"):
            validate_selection({"scheme": "uniform"})

    def test_fallback_never_counts_as_selection_or_walk(self) -> None:
        fallback = {"scheme": "uniform", "fallback": "the search failed"}
        with self.assertRaisesRegex(ValueError, "the search failed"):
            validate_selection(fallback)
        with self.assertRaisesRegex(ValueError, "unexpected dispatch"):
            record({"weights": fallback}, "small", 1, {"scheme": "uniform"})

    def test_uniform_cannot_replace_a_weighted_winner(self) -> None:
        scores = {scheme: {"min": 1, "sum": 1} for scheme in SCHEMES}
        scores["inverse"] = {"min": 2, "sum": 2}
        with self.assertRaisesRegex(ValueError, "inconsistent W60 selection"):
            validate_selection(
                dict(scheme="uniform", goals=1, weights={}, scores=scores)
            )
