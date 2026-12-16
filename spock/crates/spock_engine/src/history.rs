//! Experimental F0027 history cover. Only states reached by the preceding
//! search can become roots. Never carry a store-relative Word across searches.

use crate::{
    State, Value,
    layout::Layout,
    rt::{Error, Heap},
    word::Word,
};

pub(crate) struct Seeds<'a> {
    pub roots: Option<&'a [State]>,
}

/// Inverse of report::decode_fields, including nested flattened structs and
/// finite-domain maps. Every stage compiles against a fresh value store.
pub(crate) fn encode(layout: &Layout, heap: &mut Heap, state: &State) -> Result<Vec<Word>, Error> {
    fn place(
        layout: &Layout,
        heap: &mut Heap,
        slots: &mut [Word],
        i: usize,
        value: &Value,
    ) -> Result<(), Error> {
        let at = layout.fields[i];
        if let Some((first, n)) = at.parts {
            let Value::Struct(_, parts) = value else {
                return Err(Error::new("expected a struct in a history seed"));
            };
            if parts.len() != n as usize {
                return Err(Error::new("wrong struct width in a history seed"));
            }
            for (j, part) in parts.iter().enumerate() {
                place(layout, heap, slots, first as usize + j, part)?;
            }
        } else {
            let word = crate::trace::encode(heap, value).map_err(Error::new)?;
            let start = at.slot as usize;
            if let Some(keys) = at.keys {
                if !layout.domains[keys as usize].spread(
                    heap.store,
                    word,
                    &mut slots[start..start + at.width as usize],
                ) {
                    return Err(Error::new("map key outside its domain in a history seed"));
                }
            } else {
                slots[start] = word;
            }
        }
        Ok(())
    }
    let mut slots = vec![Word::ABSENT; layout.slots];
    for (i, value) in state.fields.iter().enumerate() {
        place(layout, heap, &mut slots, i, value)?;
    }
    Ok(slots)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Options, Outcome};

    #[test]
    fn seeded_cover_rechecks_constraints_and_deduplicates_roots() {
        let p = spock_types::load(
            "seed.spock",
            "
            struct State { n: Int }
            impl State {
                action init() -> State { State { n: 0 } }
                action step(self) -> State { State { n: self.n + 1 } }
                fn small(self) -> Bool { self.n <= 4 }
            }
            model m { init = State::init; next = State::step; constraints = [State::small]; }
        ",
            Some("m"),
        )
        .unwrap();
        let roots =
            [8, 3, 3].map(|n| State { fields: vec![Value::Int(n)], action: None, args: vec![] });
        for workers in [1, 4] {
            let options = Options { workers, progress: false, ..Options::exact() };
            let (report, _) =
                crate::search::cover_from(&p, &options, &Seeds { roots: Some(&roots) });
            assert_eq!(report.outcome, Outcome::Ok);
            assert_eq!(report.distinct, 2);
        }
    }
}
