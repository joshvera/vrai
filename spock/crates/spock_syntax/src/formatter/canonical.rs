//! Narrow, source-preserving canonicalizations. A choice that is the whole
//! body of a bound `any`, as in `any x: X { any { a(x), b(x) } }`, is redundant, and becomes
//! `any x: X { a(x), b(x) }`. Both spellings lower to the same step tree, every arm for every
//! binding from the same state, so the rewrite changes no answer.
//!
//! The rewrite removes exactly three tokens per choice, the inner `any`, `{` and `}`, and
//! nothing else: the outer body has no `let` or `require` to move, and the arms keep their
//! text. A choice with a comment beside one of those tokens stays as written, since the
//! comment would come to describe something else. The result must be the original tokens and
//! comments, but for those removed, and must parse, or formatting refuses the file.
//!
//! Parentheses around a literal record receiver are likewise redundant in `S { ... }.f()`.
//! Only those pairs are candidates; comment-adjacent or context-required parentheses stay.
//! A context requires them where a record may not start, as in an `if` condition or a binder
//! domain: `sum x in (S { y }).f()` without them is `sum x in S { y }` called with `.f()`.
//! Rather than track those contexts, the rewrite must parse back to the same tree as the
//! source with only its choices flattened.

use super::{
    layout::{Layout, PipeClosure},
    trivia::Stream,
};
use crate::{Diagnostic, Span, ast::File, parse};

/// Remove redundant wrappers, keeping any record parentheses needed to parse the context, and
/// migrate legacy `|...|` closures to `fn(...) { ... }`.
pub(super) fn simplify(
    stream: &Stream<'_>,
    file: &File,
    layout: &Layout,
) -> Result<Option<String>, Diagnostic> {
    if !layout.pipe_closures.is_empty() {
        let rewritten = rewrite_pipe_closures(stream, &layout.pipe_closures)?;
        return Ok(Some(rewritten));
    }
    let free = |tokens: &[usize]| !tokens.iter().any(|&token| stream.comment_beside(token));
    let choices: Vec<usize> = layout
        .redundant_choices
        .iter()
        .map(|choice| [choice.any, choice.open, choice.close])
        .filter(|tokens| free(tokens))
        .flatten()
        .collect();
    let parens: Vec<usize> =
        layout.record_parens.iter().filter(|pair| free(*pair)).flatten().copied().collect();
    let refused = || {
        Diagnostic::new(
            Span::default(),
            "removing redundant choice wrappers or record parentheses would change other tokens \
             or comments; source left unchanged",
        )
    };
    let shape = |source: &str| parse(source).ok().map(|tree| tree.shape());
    // Flattening a choice changes the tree on purpose; removing record parentheses must not.
    let (mut removed, mut flat, expected) = if choices.is_empty() {
        (Vec::new(), None, file.shape())
    } else {
        let removed = sorted(choices);
        let flat = without_tokens(stream, &removed);
        let expected = shape(&flat).ok_or_else(refused)?;
        (removed, Some(flat), expected)
    };
    if !parens.is_empty() {
        let all = sorted(removed.iter().chain(&parens).copied().collect());
        let candidate = without_tokens(stream, &all);
        // Where a record may not start, as in an `if` condition or a binder domain, the
        // parentheses are needed: without them the source fails to parse or parses to another
        // tree. Keep all record parentheses then, rather than refusing a valid source file.
        if shape(&candidate).is_some_and(|got| got == expected) {
            (removed, flat) = (all, Some(candidate));
        }
    }
    let Some(flat) = flat else { return Ok(None) };
    let after = Stream::new(&flat).map_err(|_| refused())?;
    if !stream.same_source_without(&removed, &after) {
        return Err(refused());
    }
    Ok(Some(flat))
}

fn sorted(mut tokens: Vec<usize>) -> Vec<usize> {
    tokens.sort_unstable();
    tokens.dedup();
    tokens
}

/// Rewrite legacy `|params| body` and `|| body` closures to `fn(params) { body }` / `fn() { body }`.
fn rewrite_pipe_closures(
    stream: &Stream<'_>,
    closures: &[PipeClosure],
) -> Result<String, Diagnostic> {
    let mut edits: Vec<(usize, usize, &'static str)> = Vec::with_capacity(closures.len() * 3);
    for pc in closures {
        let open = stream.tokens[pc.open].span;
        match pc.close {
            Some(close_idx) => {
                let close = stream.tokens[close_idx].span;
                edits.push((open.lo as usize, open.hi as usize, "fn("));
                edits.push((
                    close.lo as usize,
                    close.hi as usize,
                    if pc.body_is_block { ")" } else { ") {" },
                ));
            }
            None => {
                edits.push((
                    open.lo as usize,
                    open.hi as usize,
                    if pc.body_is_block { "fn()" } else { "fn() {" },
                ));
            }
        }
        if !pc.body_is_block {
            let end = pc.body_end as usize;
            edits.push((end, end, " }"));
        }
    }
    edits.sort_by_key(|&(lo, hi, _)| (lo, hi));
    let source = stream.source;
    let mut out = String::with_capacity(source.len() + closures.len() * 8);
    let mut at = 0;
    for (lo, hi, text) in edits {
        out.push_str(&source[at..lo]);
        out.push_str(text);
        at = hi;
    }
    out.push_str(&source[at..]);
    if parse(&out).is_err() {
        return Err(Diagnostic::new(
            Span::default(),
            "migrating `|...|` closure syntax to `fn(...) { ... }` failed to parse; source left unchanged",
        ));
    }
    Ok(out)
}

/// The source with each of the sorted tokens `removed` replaced by a space, which keeps the
/// tokens around it apart; layout then decides the spacing.
fn without_tokens(stream: &Stream<'_>, removed: &[usize]) -> String {
    let source = stream.source;
    let mut out = String::with_capacity(source.len());
    let mut at = 0;
    for &token in removed {
        let span = stream.tokens[token].span;
        out.push_str(&source[at..span.lo as usize]);
        out.push(' ');
        at = span.hi as usize;
    }
    out.push_str(&source[at..]);
    out
}
