use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};

use crate::{FQSymbol, FQTypeName, GotExhausted, Span};

// ---------------------------------------------------------------------------
// Error location — Decision 39 / Decision 42
// ---------------------------------------------------------------------------

/// 1-based line and column. The column counts Unicode scalar values.
#[non_exhaustive]
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LineCol {
    pub line: u32,
    pub col: u32,
}

impl LineCol {
    pub fn new(line: u32, col: u32) -> Self {
        Self { line, col }
    }
}

/// Range across `LineCol` coordinates — start inclusive, end exclusive
/// (matches `Span`).
#[non_exhaustive]
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LineColRange {
    pub start: LineCol,
    pub end: LineCol,
}

impl LineColRange {
    pub fn new(start: LineCol, end: LineCol) -> Self {
        Self { start, end }
    }
}

/// Where an error is, as far as its holders have learned (Decision 39).
///
/// A producer sets the facts it has when it constructs the error. The
/// position a user is shown is fixed later, by
/// [`CranelispError::locate_in`], where the text the span counts from is in
/// hand. Presentation reads the location and looks up no text.
///
/// - `span` is always present and is a byte range of the producer's text.
///   `Span::SYNTHETIC` means the producer had none. Writing `span` after the
///   position is fixed leaves the fixed position stale; no code may do so.
/// - [`file`](Self::file) is the file of that text, when it has one.
/// - [`fq`](Self::fq) is the definition the error belongs to, for post-parse
///   errors.
/// - [`line_col`](Self::line_col) is `Some` exactly when the position is
///   fixed.
/// - [`context`](Self::context) is an inline source snippet, when the
///   producer captured one.
///
/// The four optional facts sit behind one pointer, so a location is two
/// words and an error that holds one stays under clippy's
/// `result_large_err` limit. A location with none of them allocates nothing.
///
/// See `design/arch/decisions/README.md (Decision 39)`
/// for the operative rationale and `design/arch/bounded-contexts.md` §7
/// for the producer-side population matrix.
#[non_exhaustive]
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ErrorLocation {
    pub span: Span,
    detail: Option<Box<LocationDetail>>,
}

/// The optional facts of an [`ErrorLocation`], allocated on the first one set.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
struct LocationDetail {
    file: Option<PathBuf>,
    fq: Option<FQSymbol>,
    position: Option<FixedPosition>,
    context: Option<String>,
}

/// The position [`CranelispError::locate_in`] fixes. Its two facts are
/// derived from one text in one step, so neither exists without the other.
#[derive(Debug, Clone, Serialize, Deserialize)]
struct FixedPosition {
    line_col: LineColRange,
    scalars: ScalarSpan,
}

/// A range of Unicode scalar values, start inclusive and end exclusive: the
/// unit a presented span counts in. [`Span`] is a byte range everywhere.
#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
struct ScalarSpan {
    start: u32,
    end: u32,
}

impl std::fmt::Display for ScalarSpan {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}..{}", self.start, self.end)
    }
}

/// The scalar count and the line and column of a byte offset in a text.
#[derive(Clone, Copy)]
struct TextPoint {
    scalars: u32,
    line: u32,
    col: u32,
}

impl TextPoint {
    const START: Self = Self {
        scalars: 0,
        line: 1,
        col: 1,
    };

    fn after(self, ch: char) -> Self {
        let (line, col) = if ch == '\n' {
            (self.line + 1, 1)
        } else {
            (self.line, self.col + 1)
        };
        Self {
            scalars: self.scalars + 1,
            line,
            col,
        }
    }

    fn line_col(self) -> LineCol {
        LineCol::new(self.line, self.col)
    }
}

/// The span a located error presents: scalar values once its position is
/// fixed, and the producer's bytes before.
struct PresentedSpan<'a>(&'a ErrorLocation);

impl std::fmt::Display for PresentedSpan<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.0.position() {
            Some(position) => position.scalars.fmt(f),
            None => self.0.span.fmt(f),
        }
    }
}

impl ErrorLocation {
    /// Synthetic location — used by callers that don't have any concrete
    /// coordinates yet (e.g., `cranelisp-platform::manifest_to_descriptors`
    /// constructs `LoadFailed` with `ErrorLocation::unknown()`; the caller
    /// rewrites at the call site). Span is `Span::SYNTHETIC`.
    pub fn unknown() -> Self {
        Self::from_span(Span::SYNTHETIC)
    }

    /// Construct from a span only — common for typecheck/codegen sites that
    /// have a span but defer file/fq/line_col resolution to the formatter.
    pub fn from_span(span: Span) -> Self {
        Self { span, detail: None }
    }

    /// Construct from a span and file path.
    pub fn from_span_file(span: Span, file: Option<PathBuf>) -> Self {
        let mut location = Self::from_span(span);
        location.set_file(file);
        location
    }

    /// The file the error originates in, when its producer knew one.
    pub fn file(&self) -> Option<&Path> {
        self.detail.as_ref()?.file.as_deref()
    }

    /// The definition the error belongs to, when its producer knew one.
    pub fn fq(&self) -> Option<&FQSymbol> {
        self.detail.as_ref()?.fq.as_ref()
    }

    /// The 1-based line and column range, counted in Unicode scalar values.
    /// `Some` exactly when [`CranelispError::locate_in`] has fixed the
    /// position.
    pub fn line_col(&self) -> Option<&LineColRange> {
        Some(&self.position()?.line_col)
    }

    fn position(&self) -> Option<&FixedPosition> {
        self.detail.as_ref()?.position.as_ref()
    }

    fn presented_span(&self) -> PresentedSpan<'_> {
        PresentedSpan(self)
    }

    /// [`CranelispError::locate_in`] for this location.
    fn locate_in(&mut self, file: Option<&Path>, text: &str) {
        if self.span == Span::SYNTHETIC || self.position().is_some() {
            return;
        }
        // A character wholly before the start precedes the span, so a start
        // inside a character rounds down; a character that begins before the
        // end is within it, so an end inside a character rounds up.
        let (span_start, span_end) = (self.span.start as usize, self.span.end as usize);
        let (mut start, mut end) = (TextPoint::START, TextPoint::START);
        for (offset, ch) in text.char_indices() {
            if offset >= span_end.max(span_start) {
                break;
            }
            if offset + ch.len_utf8() <= span_start {
                start = start.after(ch);
            }
            end = end.after(ch);
        }
        self.set_file(file.map(Path::to_path_buf));
        self.detail.get_or_insert_with(Box::default).position = Some(FixedPosition {
            line_col: LineColRange::new(start.line_col(), end.line_col()),
            scalars: ScalarSpan {
                start: start.scalars,
                end: end.scalars,
            },
        });
    }

    /// The inline source snippet, when the producer captured one.
    pub fn context(&self) -> Option<&str> {
        self.detail.as_ref()?.context.as_deref()
    }

    /// Set or clear the originating file.
    pub fn set_file(&mut self, file: Option<PathBuf>) {
        if let Some(detail) = self.detail_for(file.is_some()) {
            detail.file = file;
        }
    }

    /// Set or clear the definition the error belongs to.
    pub fn set_fq(&mut self, fq: Option<FQSymbol>) {
        if let Some(detail) = self.detail_for(fq.is_some()) {
            detail.fq = fq;
        }
    }

    /// Set or clear the inline source snippet.
    pub fn set_context(&mut self, context: Option<String>) {
        if let Some(detail) = self.detail_for(context.is_some()) {
            detail.context = context;
        }
    }

    /// The detail to write a fact into. Clearing a fact on a location that
    /// holds none allocates nothing.
    fn detail_for(&mut self, setting: bool) -> Option<&mut LocationDetail> {
        if setting {
            Some(self.detail.get_or_insert_with(Box::default))
        } else {
            self.detail.as_deref_mut()
        }
    }
}

// ---------------------------------------------------------------------------
// CranelispError — variant reshape (Decision 39)
// ---------------------------------------------------------------------------

/// Every error carries an [`ErrorLocation`].
///
/// `Display` prints a located variant's span in Unicode scalar values once
/// [`locate_in`](Self::locate_in) has fixed its position, and in the
/// producer's bytes before. Embedding one error's `Display` in another's
/// message therefore keeps the unit.
#[non_exhaustive]
#[derive(Debug)]
pub enum CranelispError {
    ParseError {
        message: String,
        location: ErrorLocation,
    },
    TypeError {
        message: String,
        location: ErrorLocation,
    },
    CodegenError {
        message: String,
        location: ErrorLocation,
    },
    ModuleError {
        message: String,
        location: ErrorLocation,
    },
    MacroError {
        message: String,
        location: ErrorLocation,
    },
    /// Platform-origin failures — DLL load, manifest parse, ABI or schema mismatch.
    /// Decision 42.
    Platform(PlatformError),
    /// A module's slot table is full: a callable's slot could not be minted.
    ///
    /// `exhausted.definition` is the table key whose mint failed; the binary
    /// locates the refusal from it. `location` is synthetic until it does.
    ModuleCapacity {
        exhausted: GotExhausted,
        location: ErrorLocation,
    },
}

impl CranelispError {
    /// Backwards-compatible accessor — returns the underlying span. Most
    /// variants always have a span on their location; the `Platform` variant
    /// delegates to its inner `PlatformError`.
    pub fn span(&self) -> Span {
        match self {
            CranelispError::ParseError { location, .. }
            | CranelispError::TypeError { location, .. }
            | CranelispError::CodegenError { location, .. }
            | CranelispError::ModuleError { location, .. }
            | CranelispError::MacroError { location, .. }
            | CranelispError::ModuleCapacity { location, .. } => location.span,
            CranelispError::Platform(p) => p.location().span,
        }
    }

    /// Fix this error's position against `text`, the text its span counts
    /// from, and `file`, that text's file if it has one.
    ///
    /// Records together the 1-based line and column range and the span in
    /// Unicode scalar values, and sets the location's file to `file`,
    /// replacing or clearing one it held. The byte span is unchanged.
    ///
    /// - Changes nothing when the span is `Span::SYNTHETIC`, which names no
    ///   text, or when the position is already fixed: the first text wins,
    ///   so an error about one module keeps its position as it passes
    ///   through another's turn.
    /// - Total: an offset inside a character rounds outward, the start down
    ///   and the end up, and an offset past the text takes its end.
    ///
    /// The caller owes the right text; nothing here can check it.
    pub fn locate_in(&mut self, file: Option<&Path>, text: &str) {
        let location = match self {
            CranelispError::ParseError { location, .. }
            | CranelispError::TypeError { location, .. }
            | CranelispError::CodegenError { location, .. }
            | CranelispError::ModuleError { location, .. }
            | CranelispError::MacroError { location, .. }
            | CranelispError::ModuleCapacity { location, .. } => location,
            CranelispError::Platform(
                PlatformError::LoadFailed { location, .. }
                | PlatformError::ManifestNotFound { location, .. }
                | PlatformError::AbiVersionMismatch { location, .. }
                | PlatformError::LayoutHashMismatch { location, .. },
            ) => location,
        };
        location.locate_in(file, text);
    }

    pub fn message(&self) -> &str {
        match self {
            CranelispError::ParseError { message, .. }
            | CranelispError::TypeError { message, .. }
            | CranelispError::CodegenError { message, .. }
            | CranelispError::ModuleError { message, .. }
            | CranelispError::MacroError { message, .. } => message,
            CranelispError::Platform(p) => p.message_static(),
            CranelispError::ModuleCapacity { .. } => "module slot table full",
        }
    }

    /// Return the `ErrorLocation` for this error. Every variant carries a
    /// location per Decisions 39 + 42 — the type-level invariant is enforced
    /// structurally by the variant shape (every variant has a `location:
    /// ErrorLocation` field; `Platform(p)` delegates to `p.location()`).
    pub fn location(&self) -> &ErrorLocation {
        match self {
            CranelispError::ParseError { location, .. }
            | CranelispError::TypeError { location, .. }
            | CranelispError::CodegenError { location, .. }
            | CranelispError::ModuleError { location, .. }
            | CranelispError::MacroError { location, .. }
            | CranelispError::ModuleCapacity { location, .. } => location,
            CranelispError::Platform(p) => p.location(),
        }
    }
}

impl std::fmt::Display for CranelispError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            CranelispError::ParseError { message, location } => {
                write!(f, "parse error at {}: {message}", location.presented_span())
            }
            CranelispError::TypeError { message, location } => {
                write!(f, "type error at {}: {message}", location.presented_span())
            }
            CranelispError::CodegenError { message, location } => {
                write!(
                    f,
                    "codegen error at {}: {message}",
                    location.presented_span()
                )
            }
            CranelispError::ModuleError { message, location } => {
                if let Some(path) = location.file() {
                    write!(
                        f,
                        "module error in {}: at {}: {message}",
                        path.display(),
                        location.presented_span()
                    )
                } else {
                    write!(
                        f,
                        "module error at {}: {message}",
                        location.presented_span()
                    )
                }
            }
            CranelispError::MacroError { message, location } => {
                write!(f, "macro error at {}: {message}", location.presented_span())
            }
            CranelispError::Platform(p) => write!(f, "{p}"),
            CranelispError::ModuleCapacity {
                exhausted,
                location,
            } => {
                if location.span == Span::SYNTHETIC {
                    write!(f, "module capacity error: {exhausted}")
                } else {
                    write!(
                        f,
                        "module capacity error at {}: {exhausted}",
                        location.presented_span()
                    )
                }
            }
        }
    }
}

impl std::error::Error for CranelispError {}

impl From<PlatformError> for CranelispError {
    fn from(err: PlatformError) -> Self {
        CranelispError::Platform(err)
    }
}

// ---------------------------------------------------------------------------
// PlatformError — Decision 42
// ---------------------------------------------------------------------------

/// Platform-origin failures — DLL load, manifest parse, ABI or schema
/// layout mismatch. Per Decision 42 — coordinates as data; `int`'s
/// `Sess::format_error` consumes via `CranelispError::Platform(PlatformError)`
/// and selects display strategy via Decision 39's mode-conditional source
/// resolution.
///
/// `cranelisp-platform`'s `manifest_to_descriptors` constructs the
/// `LoadFailed` variant with `ErrorLocation::unknown()`; the integration
/// layer (`int::load_platform_dll`) rewrites the `dll` path and
/// `location` fields at the call site so the user sees
/// `lib/main.cl:42:7: error: platform "stdio" not found in search path`
/// rather than a free-floating string.
#[non_exhaustive]
#[derive(Debug, Clone)]
pub enum PlatformError {
    /// DLL could not be loaded from the search path.
    LoadFailed {
        dll: PathBuf,
        cause: String,
        location: ErrorLocation,
    },
    /// DLL was found but its manifest is missing or unreadable.
    ManifestNotFound {
        dll: PathBuf,
        location: ErrorLocation,
    },
    /// DLL's declared ABI version does not match the runtime's expected version.
    AbiVersionMismatch {
        dll: PathBuf,
        expected: u32,
        found: u32,
        location: ErrorLocation,
    },
    /// The host-regenerated schema layout hash does not match the DLL's
    /// exported `__cranelisp_layout_hash_<name>` — the platform's embedded
    /// schema is stale relative to the live type modules. Refused in
    /// `--run` / `--link`; the REPL warns-and-loads instead (the
    /// regeneration bootstrap, `platform-interface.md` §5.5.4). Carries the
    /// platform name + both hashes so the message can direct the user to
    /// rebuild the platform.
    LayoutHashMismatch {
        dll: PathBuf,
        platform: String,
        /// host-regenerated (canonical) hash
        expected: String,
        /// DLL-exported hash
        found: String,
        location: ErrorLocation,
    },
}

impl PlatformError {
    /// Single accessor — every variant carries an `ErrorLocation`.
    pub fn location(&self) -> &ErrorLocation {
        match self {
            PlatformError::LoadFailed { location, .. }
            | PlatformError::ManifestNotFound { location, .. }
            | PlatformError::AbiVersionMismatch { location, .. }
            | PlatformError::LayoutHashMismatch { location, .. } => location,
        }
    }

    /// Internal helper for `CranelispError::message()` — yields a static
    /// description per variant; the human-readable variant data is in `Display`.
    fn message_static(&self) -> &'static str {
        match self {
            PlatformError::LoadFailed { .. } => "platform DLL load failed",
            PlatformError::ManifestNotFound { .. } => "platform manifest not found",
            PlatformError::AbiVersionMismatch { .. } => "platform ABI version mismatch",
            PlatformError::LayoutHashMismatch { .. } => "platform schema layout hash mismatch",
        }
    }
}

impl std::fmt::Display for PlatformError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            PlatformError::LoadFailed { dll, cause, .. } => {
                write!(f, "failed to load DLL {}: {}", dll.display(), cause)
            }
            PlatformError::ManifestNotFound { dll, .. } => write!(
                f,
                "DLL {} has no `cranelisp_platform_manifest` symbol",
                dll.display()
            ),
            PlatformError::AbiVersionMismatch {
                dll,
                expected,
                found,
                ..
            } => write!(
                f,
                "DLL {} ABI version {} does not match expected {}",
                dll.display(),
                found,
                expected
            ),
            PlatformError::LayoutHashMismatch {
                dll,
                platform,
                expected,
                found,
                ..
            } => write!(
                f,
                "platform `{}` ({}): embedded schema is out of date \
                 (expected layout hash {}, found {}) — \
                 run `/platform-schema {}` and rebuild the platform",
                platform,
                dll.display(),
                expected,
                found,
                platform
            ),
        }
    }
}

impl std::error::Error for PlatformError {}

// ---------------------------------------------------------------------------
// ResolutionGap
// ---------------------------------------------------------------------------

/// The recoverable "this dependency is not ready" signal.
///
/// Typecheck is the sole producer, inside `cranelisp_typecheck::CheckError::Gap`.
/// The binary is the sole consumer: it loads or waits on the module the gap
/// names, then retries the cluster. A gap carries no span and is never
/// persisted. Macro recognition raises no gap; the binary drives a macro
/// head's module itself.
#[non_exhaustive]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ResolutionGap {
    /// A qualified value, constructor or pattern reference names a module
    /// that is not loaded, or a member absent from a loaded module. The
    /// consumer typechecks `fq.module` and retries.
    SymbolTypechecked(FQSymbol),

    /// A qualified name in a type position or a trait bound names, after
    /// alias substitution, a module other than the current one that is not
    /// loaded, or that is present and lacks the member. The consumer decides
    /// from the module's live state, as for [`Self::SymbolTypechecked`]: it
    /// typechecks a module not yet loaded and retries, and reports a module
    /// already loaded as having no such member.
    Type(FQTypeName),
}

// ---------------------------------------------------------------------------
// Warnings (unchanged)
// ---------------------------------------------------------------------------

/// Classification of non-fatal diagnostics.
/// Enables filtering, counting by category, and future `-Werror=<kind>` support.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum WarningKind {
    /// A binding is defined but never referenced.
    UnusedBinding,
    /// A match arm can never be reached (dominated by earlier patterns).
    UnreachableArm,
    /// A binding shadows an existing binding in an outer scope.
    ShadowedName,
    /// A warning that does not fit a structured category.
    Other,
}

/// Non-fatal diagnostic accumulated during compilation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Warning {
    pub kind: WarningKind,
    pub message: String,
    pub span: Span,
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests;
