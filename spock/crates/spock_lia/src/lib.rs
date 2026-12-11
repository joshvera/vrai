//! Spike: an in-house linear integer arithmetic procedure for `spock prove`'s obligations, with
//! certificates a Lean kernel checks (`formal/Lia`). Not wired into `spock`.
// Spike code: checked arithmetic methods on `Rat` and `Lit` mirror the std operator names.
#![allow(clippy::should_implement_trait, clippy::collapsible_if, clippy::blocks_in_conditions)]

pub mod check;
pub mod front;
pub mod lean;
pub mod problem;
pub mod rat;
pub mod sexp;
pub mod simplex;
pub mod solver;
