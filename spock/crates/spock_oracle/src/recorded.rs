//! TLC's answers, recorded once and committed, so that CI holds spock to TLC on every pair
//! without Java, TLC or a checkout of tlaplus/Examples.
//!
//! `spock_oracle --examples DIR --record FILE` runs TLC on every selected pair, including those
//! whose pair says TLC takes too long, and writes what it answered with the TLC version and the
//! Examples commit. `spock_oracle --answers FILE` then checks spock against that file. A pair
//! the file has no answer for fails, so a new or changed pair needs a new recording.

use std::path::Path;

use serde::{Deserialize, Serialize};

use crate::{Pair, answer::Answer, edits};

/// TLC's answers on the pairs, and what they were made with.
#[derive(Serialize, Deserialize)]
pub struct Recorded {
    /// The version TLC prints, which names its build: "TLC2 Version 2026.12.11.005309 (rev: ...)".
    pub tlc: String,
    /// The tlaplus/Examples commit the pairs' TLA+ paths were read from.
    pub examples: String,
    pub answers: Vec<Entry>,
}

/// TLC's answer on one pair.
#[derive(Serialize, Deserialize)]
pub struct Entry {
    pub spock: String,
    pub model: String,
    pub tla: String,
    pub cfg: String,
    /// How the checked config differs from the pair's, as the oracle prints it.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub edits: String,
    pub answer: Answer,
}

impl Entry {
    pub fn new(pair: &Pair, answer: Answer) -> Entry {
        Entry {
            spock: pair.spock.clone(),
            model: pair.model.clone(),
            tla: pair.tla.clone(),
            cfg: pair.cfg.clone(),
            edits: edits(pair),
            answer,
        }
    }

    /// Whether this is the answer on `pair`: the same port and model, the same TLA+ spec and
    /// config, changed the same way.
    fn is(&self, pair: &Pair) -> bool {
        (&self.spock, &self.model, &self.tla, &self.cfg)
            == (&pair.spock, &pair.model, &pair.tla, &pair.cfg)
            && self.edits == edits(pair)
    }
}

impl Recorded {
    pub fn load(path: &Path) -> Result<Recorded, String> {
        std::fs::read_to_string(path)
            .map_err(|err| err.to_string())
            .and_then(|text| serde_json::from_str(&text).map_err(|err| err.to_string()))
            .map_err(|err| format!("{}: {err}", path.display()))
    }

    pub fn save(&self, path: &Path) -> Result<(), String> {
        let text = serde_json::to_string_pretty(self).map_err(|err| err.to_string())?;
        std::fs::write(path, text + "\n").map_err(|err| format!("{}: {err}", path.display()))
    }

    /// TLC's recorded answer on the pair, or why there is none.
    pub fn answer(&self, pair: &Pair) -> Result<Answer, String> {
        self.answers
            .iter()
            .find(|entry| entry.is(pair))
            .map(|entry| entry.answer.clone())
            .ok_or_else(|| {
                format!(
                    "no recorded TLC answer on {}{}: record one with spock_oracle --record",
                    pair.cfg,
                    edits(pair)
                )
            })
    }
}

/// The tlaplus/Examples commit checked out in `examples`, or "unknown".
pub fn examples_commit(examples: &Path) -> String {
    std::process::Command::new("git")
        .arg("-C")
        .arg(examples)
        .args(["rev-parse", "HEAD"])
        .output()
        .ok()
        .filter(|output| output.status.success())
        .map(|output| String::from_utf8_lossy(&output.stdout).trim().to_owned())
        .unwrap_or_else(|| "unknown".to_owned())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pair(cfg: &str, symmetry: bool) -> Pair {
        serde_json::from_value(serde_json::json!({
            "spock": "specs/s.spock", "model": "m", "tla": "t/S.tla", "cfg": cfg,
            "symmetry": symmetry,
        }))
        .unwrap()
    }

    #[test]
    fn finds_an_answer_by_pair_and_edits_and_round_trips() {
        let answer = Answer::not_run("x".to_owned());
        let recorded = Recorded {
            tlc: "TLC2 Version test".to_owned(),
            examples: "abc".to_owned(),
            answers: vec![Entry::new(&pair("t/S.cfg", false), answer.clone())],
        };
        assert_eq!(recorded.answer(&pair("t/S.cfg", false)), Ok(answer));
        // Another config, or the same one with its symmetry kept, has no answer.
        assert!(recorded.answer(&pair("t/T.cfg", false)).is_err());
        assert!(recorded.answer(&pair("t/S.cfg", true)).is_err());
        let text = serde_json::to_string(&recorded).unwrap();
        let back: Recorded = serde_json::from_str(&text).unwrap();
        assert_eq!(back.answer(&pair("t/S.cfg", false)), recorded.answer(&pair("t/S.cfg", false)));
    }
}
