//! A source text with its file, and the reader door over it
//! (`design/int/s130-src-defects.md` §17.3).
//!
//! An error's span counts bytes of one text. [`SourceText::located`] fixes the
//! error's presented position while that text is in hand; the error carries it
//! from then on, and presentation looks up no text. Nothing else in the binary
//! calls `CranelispError::locate_in`.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use cranelisp_types::{CranelispError, Sexp};

/// The text an error's span counts from: a module's file, or an input typed at
/// the prompt, which has no file.
#[derive(Debug, Default)]
pub(crate) struct SourceText {
    file: Option<PathBuf>,
    text: String,
}

/// A text's forms with the text they were read from. Only
/// [`SourceText::read`] makes one, so a module's registration cannot pair
/// forms with another text.
#[derive(Debug, Clone)]
pub(crate) struct ReadSource {
    forms: Arc<[Sexp]>,
    text: Arc<SourceText>,
}

impl SourceText {
    pub(crate) fn of_file(file: &Path, text: String) -> Arc<Self> {
        Arc::new(SourceText {
            file: Some(file.to_path_buf()),
            text,
        })
    }

    pub(crate) fn of_input(text: &str) -> Arc<Self> {
        Arc::new(SourceText {
            file: None,
            text: text.to_string(),
        })
    }

    pub(crate) fn as_str(&self) -> &str {
        &self.text
    }

    /// The reader door: every production parse whose error is used.
    pub(crate) fn read(self: Arc<Self>) -> Result<ReadSource, CranelispError> {
        match cranelisp_frontend::parse(&self.text) {
            Ok(forms) => Ok(ReadSource {
                forms: forms.into(),
                text: self,
            }),
            Err(error) => Err(self.located(error)),
        }
    }

    /// `error` with its position fixed against this text, unless an earlier
    /// text already fixed it or its span names no text. A capacity refusal
    /// about a whole module has no position but still belongs to the module's
    /// file (`design/int/s130-src-defects.md` §5.4).
    pub(crate) fn located(&self, mut error: CranelispError) -> CranelispError {
        error.locate_in(self.file.as_deref(), &self.text);
        if let (Some(file), CranelispError::ModuleCapacity { location, .. }) =
            (&self.file, &mut error)
            && location.file().is_none()
        {
            location.set_file(Some(file.clone()));
        }
        error
    }
}

impl ReadSource {
    pub(crate) fn forms(&self) -> &Arc<[Sexp]> {
        &self.forms
    }

    pub(crate) fn text(&self) -> &Arc<SourceText> {
        &self.text
    }
}

#[cfg(test)]
mod tests;
