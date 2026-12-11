//! The compilation nesting limit's one unit of count and its one diagnostic
//! (spec appendix C §C.7; `design/frontend/frontend.md` §4).
//!
//! A list, a vector and an annotated form each take one level below the form
//! that holds them; an atom takes none. A refusal names the innermost written
//! node on the refused path: a node is written when its span is non-empty,
//! which every node the reader produces is and every synthetic node is not.

use std::cell::Cell;

use cranelisp_types::{CranelispError, ErrorLocation, Sexp, Span};

use crate::COMPILATION_NESTING_LIMIT;

/// A position on one descent through a form.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Descent {
    level: usize,
    /// Where a refusal at or below this position is located.
    at: Span,
}

impl Descent {
    /// Above a form's root, held to [`COMPILATION_NESTING_LIMIT`].
    pub(crate) const ROOT: Descent = Descent {
        level: 0,
        at: Span::SYNTHETIC,
    };

    /// The position of `node`, one of this position's children, refusing it
    /// when it is a compound form past the limit.
    pub(crate) fn enter(self, node: &Sexp) -> Result<Descent, CranelispError> {
        if !takes_level(node) {
            return Ok(self);
        }
        let span = node.span();
        let at = if is_written(span) || !is_written(self.at) {
            span
        } else {
            self.at
        };
        let here = Descent {
            level: self.level + 1,
            at,
        };
        if here.level > COMPILATION_NESTING_LIMIT {
            return Err(here.refusal());
        }
        Ok(here)
    }

    /// Refuses when a tree emitted for this position, carrying `span`, is
    /// `depth` levels deep and so would pass the limit counted from its own
    /// root. The refusal is located at `span` when it is written.
    pub(crate) fn check_emitted(self, depth: usize, span: Span) -> Result<(), CranelispError> {
        if depth > COMPILATION_NESTING_LIMIT {
            return Err(refusal(if is_written(span) { span } else { self.at }));
        }
        Ok(())
    }

    fn refusal(self) -> CranelispError {
        refusal(self.at)
    }
}

fn takes_level(node: &Sexp) -> bool {
    match node {
        Sexp::List(..) | Sexp::Bracket(..) | Sexp::Annotated { .. } => true,
        Sexp::Symbol(..)
        | Sexp::Int(..)
        | Sexp::Float(..)
        | Sexp::Bool(..)
        | Sexp::Str(..)
        | Sexp::Comment(..) => false,
    }
}

fn is_written(span: Span) -> bool {
    span.start < span.end
}

/// The refusal every frontend walk reports. It names the limit and its value
/// so it reads apart from the macro expansion and trait instantiation limits.
pub(crate) fn refusal(at: Span) -> CranelispError {
    CranelispError::ParseError {
        message: format!(
            "form nests too deeply: it passes the compilation nesting limit of \
             {COMPILATION_NESTING_LIMIT} levels"
        ),
        location: ErrorLocation::from_span(at),
    }
}

thread_local! {
    /// The AST build's position on the current thread's descent.
    static GATE: Cell<Descent> = const { Cell::new(Descent::ROOT) };
}

/// One level of the AST build's descent, held while a node's subtree is
/// built and released on every exit, an error or an unwind included. The
/// count is therefore a function of the current descent alone: an entry
/// called from rest starts at the root, and a nested call continues the
/// count of the subtree it builds.
#[must_use = "the level is released when the guard drops"]
pub(crate) struct GateLevel {
    above: Descent,
}

impl GateLevel {
    pub(crate) fn enter(node: &Sexp) -> Result<GateLevel, CranelispError> {
        let above = GATE.get();
        GATE.set(above.enter(node)?);
        Ok(GateLevel { above })
    }
}

impl Drop for GateLevel {
    fn drop(&mut self) {
        GATE.set(self.above);
    }
}

/// Runs `f` on a thread with the binary's 64 MiB compile-thread stack, so a
/// fixture at the limit measures the walk rather than the test thread.
#[cfg(test)]
pub(crate) fn on_compile_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(f)
        .expect("spawn compile-stack thread")
        .join()
        .expect("compile-stack thread")
}
