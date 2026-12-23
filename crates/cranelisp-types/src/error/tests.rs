use super::*;

fn layout_hash_mismatch() -> PlatformError {
    PlatformError::LayoutHashMismatch {
        dll: PathBuf::from("/some/path/libstdio.dylib"),
        platform: "stdio".to_string(),
        expected: "abc123".to_string(),
        found: "def456".to_string(),
        location: ErrorLocation::unknown(),
    }
}

#[test]
fn layout_hash_mismatch_message_includes_rebuild_guidance() {
    let err = layout_hash_mismatch();
    let msg = err.to_string();
    // The platform name, both hashes, and the rebuild guidance must all
    // appear so the user knows what is stale and what to do.
    assert!(msg.contains("stdio"), "names the platform: {msg}");
    assert!(msg.contains("abc123"), "names the expected hash: {msg}");
    assert!(msg.contains("def456"), "names the found hash: {msg}");
    assert!(
        msg.contains("/platform-schema"),
        "points at /platform-schema: {msg}"
    );
    assert!(
        msg.contains("rebuild the platform"),
        "tells the user to rebuild: {msg}"
    );
}

#[test]
fn layout_hash_mismatch_static_message() {
    let err = layout_hash_mismatch();
    assert_eq!(err.message_static(), "platform schema layout hash mismatch");
}

#[test]
fn layout_hash_mismatch_location_accessor() {
    let err = layout_hash_mismatch();
    // Every variant carries an ErrorLocation per Decision 0042.
    assert_eq!(err.location().span, Span::SYNTHETIC);
}

#[test]
fn layout_hash_mismatch_surfaces_through_cranelisp_error() {
    // The refusal reaches the formatter via CranelispError::Platform.
    let err: CranelispError = layout_hash_mismatch().into();
    let msg = err.to_string();
    assert!(msg.contains("stdio"), "delegates to PlatformError: {msg}");
    assert!(matches!(err, CranelispError::Platform(_)));
}

// --- Row EL-1: the location is one pointer beyond its span ---

#[test]
fn a_location_and_the_errors_that_hold_one_stay_under_the_large_error_limit() {
    // Clippy's `result_large_err` fires at 128 bytes. `CranelispError` is the
    // error of every typecheck signature.
    assert_eq!(std::mem::size_of::<ErrorLocation>(), 16);
    assert!(std::mem::size_of::<CranelispError>() < 128);
    assert!(std::mem::size_of::<PlatformError>() < 128);
}

#[test]
fn each_optional_fact_reads_back_what_was_set_and_nothing_else() {
    let mut location = ErrorLocation::from_span(Span::new(3, 9));
    assert_eq!(location.span, Span::new(3, 9));
    assert!(location.file().is_none());
    assert!(location.fq().is_none());
    assert!(location.line_col().is_none());
    assert!(location.context().is_none());

    let fq = FQSymbol {
        module: crate::ModuleFullPath::from("m"),
        symbol: crate::Symbol::from("f"),
    };
    location.set_file(Some(PathBuf::from("a.cl")));
    location.set_fq(Some(fq.clone()));
    location.set_context(Some("(f)".into()));
    assert_eq!(location.file(), Some(Path::new("a.cl")));
    assert_eq!(location.fq(), Some(&fq));
    assert!(location.line_col().is_none());
    assert_eq!(location.context(), Some("(f)"));

    location.set_context(None);
    assert!(location.context().is_none());
    assert_eq!(location.file(), Some(Path::new("a.cl")));
    assert_eq!(location.fq(), Some(&fq));
}

#[test]
fn clearing_a_fact_on_a_bare_location_allocates_nothing() {
    let mut location = ErrorLocation::unknown();
    location.set_file(None);
    location.set_context(None);
    assert!(location.detail.is_none());
    assert!(
        ErrorLocation::from_span_file(Span::SYNTHETIC, None)
            .detail
            .is_none()
    );
    assert_eq!(
        ErrorLocation::from_span_file(Span::SYNTHETIC, Some(PathBuf::from("a.cl"))).file(),
        Some(Path::new("a.cl"))
    );
}

// --- Row MC-1: the capacity refusal keeps its kind ---

fn capacity_error(location: ErrorLocation) -> CranelispError {
    CranelispError::ModuleCapacity {
        exhausted: GotExhausted {
            module: crate::ModuleFullPath::from("m"),
            definition: crate::Symbol::from("late"),
        },
        location,
    }
}

#[test]
fn an_unlocated_capacity_refusal_names_its_kind_and_no_position() {
    let error = capacity_error(ErrorLocation::unknown());
    let text = error.to_string();
    assert!(text.starts_with("module capacity error: "), "{text}");
    assert!(!text.contains("type error"), "{text}");
    assert!(!text.contains("0..0"), "{text}");
    assert_eq!(error.message(), "module slot table full");
    assert_eq!(error.span(), Span::SYNTHETIC);
}

#[test]
fn a_located_capacity_refusal_reads_its_location() {
    let error = capacity_error(ErrorLocation::from_span(Span::new(4, 12)));
    assert!(
        error
            .to_string()
            .starts_with("module capacity error at 4..12: ")
    );
    assert_eq!(error.span(), Span::new(4, 12));
    assert_eq!(error.location().span, Span::new(4, 12));
}

// --- Row EL-2: an error's position is fixed in its text ---

/// `missing` is bytes 12..19 and scalars 11..18: `é` is two bytes.
const ACCENTED: &str = "(begin \"é\" missing)";
/// The ASCII twin: bytes and scalars agree at 11..18.
const PLAIN: &str = "(begin \"e\" missing)";

/// Every variant whose `Display` prints its span, located at `span`.
fn span_presenting_errors(span: Span) -> Vec<CranelispError> {
    let at = || ErrorLocation::from_span(span);
    let message = || "m".to_string();
    vec![
        CranelispError::ParseError {
            message: message(),
            location: at(),
        },
        CranelispError::TypeError {
            message: message(),
            location: at(),
        },
        CranelispError::CodegenError {
            message: message(),
            location: at(),
        },
        CranelispError::ModuleError {
            message: message(),
            location: at(),
        },
        CranelispError::ModuleError {
            message: message(),
            location: ErrorLocation::from_span_file(span, Some(PathBuf::from("m.cl"))),
        },
        CranelispError::MacroError {
            message: message(),
            location: at(),
        },
        capacity_error(at()),
    ]
}

fn type_error(location: ErrorLocation) -> CranelispError {
    CranelispError::TypeError {
        message: "m".to_string(),
        location,
    }
}

#[test]
fn every_span_presenting_variant_prints_scalars_once_its_position_is_fixed() {
    for mut error in span_presenting_errors(Span::new(12, 19)) {
        let before = error.to_string();
        assert!(before.contains("at 12..19: "), "bytes before: {before}");
        assert!(error.location().line_col().is_none());

        error.locate_in(None, ACCENTED);
        let after = error.to_string();
        assert!(after.contains("at 11..18: "), "scalars after: {after}");
        assert!(!after.contains("12..19"), "no byte span left: {after}");
        // The byte span stays for the readers that compare it with byte spans.
        assert_eq!(error.span(), Span::new(12, 19));
        assert!(error.location().line_col().is_some());
    }
}

#[test]
fn an_ascii_text_presents_its_bytes() {
    for mut error in span_presenting_errors(Span::new(11, 18)) {
        let before = error.to_string();
        let file = error.location().file().map(Path::to_path_buf);
        error.locate_in(file.as_deref(), PLAIN);
        assert_eq!(error.to_string(), before);
        assert!(before.contains("at 11..18: "), "{before}");
    }
}

#[test]
fn a_four_byte_character_before_the_span_shifts_it_by_three() {
    let mut error = type_error(ErrorLocation::from_span(Span::new(14, 21)));
    error.locate_in(None, "(begin \"𝄞\" missing)");
    assert_eq!(error.to_string(), "type error at 11..18: m");
}

#[test]
fn a_platform_error_takes_its_position_and_the_texts_file() {
    let mut error: CranelispError = PlatformError::ManifestNotFound {
        dll: PathBuf::from("libp.dylib"),
        location: ErrorLocation::from_span_file(
            Span::new(12, 19),
            Some(PathBuf::from("libp.dylib")),
        ),
    }
    .into();
    let before = error.to_string();
    error.locate_in(Some(Path::new("user.cl")), ACCENTED);
    // The library stays in the message; the file is the file of the text.
    assert_eq!(error.to_string(), before);
    assert_eq!(error.location().file(), Some(Path::new("user.cl")));
    assert_eq!(
        error.location().line_col(),
        Some(&LineColRange::new(LineCol::new(1, 12), LineCol::new(1, 19)))
    );
}

#[test]
fn a_span_ending_inside_a_character_rounds_outward() {
    // `é` is bytes 1..3 of "aéb"; byte 2 is inside it.
    let mut error = type_error(ErrorLocation::from_span(Span::new(2, 2)));
    error.locate_in(None, "aéb");
    assert_eq!(error.to_string(), "type error at 1..2: m");
}

#[test]
fn a_span_past_the_text_takes_its_end() {
    let mut error = type_error(ErrorLocation::from_span(Span::new(1, 9)));
    error.locate_in(None, "aé");
    assert_eq!(error.to_string(), "type error at 1..2: m");
}

#[test]
fn a_synthetic_span_is_left_alone() {
    let mut error = type_error(ErrorLocation::from_span_file(
        Span::SYNTHETIC,
        Some(PathBuf::from("lib.cl")),
    ));
    error.locate_in(Some(Path::new("user.cl")), ACCENTED);
    assert_eq!(error.to_string(), "type error at 0..0: m");
    assert!(error.location().line_col().is_none());
    assert_eq!(error.location().file(), Some(Path::new("lib.cl")));

    let mut bare = type_error(ErrorLocation::unknown());
    bare.locate_in(None, ACCENTED);
    assert!(bare.location().detail.is_none());
}

#[test]
fn line_and_column_count_scalars_on_a_later_line() {
    // `x` is byte 7 and scalar 5, at line 2 column 4.
    let mut error = type_error(ErrorLocation::from_span(Span::new(7, 8)));
    error.locate_in(None, "é\n é x");
    assert_eq!(error.to_string(), "type error at 5..6: m");
    assert_eq!(
        error.location().line_col(),
        Some(&LineColRange::new(LineCol::new(2, 4), LineCol::new(2, 5)))
    );
}

#[test]
fn the_first_text_wins() {
    let mut error = type_error(ErrorLocation::from_span(Span::new(12, 19)));
    error.locate_in(Some(Path::new("dep.cl")), ACCENTED);
    let fixed = error.to_string();
    let line_col = error.location().line_col().cloned();

    error.locate_in(
        Some(Path::new("importer.cl")),
        "\n\n\n(import [dep [f]]) ééééé",
    );
    assert_eq!(error.to_string(), fixed);
    assert_eq!(error.location().line_col().cloned(), line_col);
    assert_eq!(error.location().file(), Some(Path::new("dep.cl")));
}

#[test]
fn a_cloned_location_keeps_the_fixed_position() {
    let mut error = type_error(ErrorLocation::from_span(Span::new(12, 19)));
    error.locate_in(Some(Path::new("dep.cl")), ACCENTED);
    let mut copy = type_error(error.location().clone());
    assert_eq!(copy.to_string(), "type error at 11..18: m");
    // The copy is fixed, so a later text does not move it.
    copy.locate_in(None, PLAIN);
    assert_eq!(copy.to_string(), "type error at 11..18: m");
    assert_eq!(copy.location().file(), Some(Path::new("dep.cl")));
}

#[test]
fn the_file_becomes_the_texts_and_none_clears_it() {
    let held = || ErrorLocation::from_span_file(Span::new(12, 19), Some(PathBuf::from("a.cl")));

    let mut replaced = type_error(held());
    replaced.locate_in(Some(Path::new("b.cl")), ACCENTED);
    assert_eq!(replaced.location().file(), Some(Path::new("b.cl")));

    let mut cleared = type_error(held());
    cleared.locate_in(None, ACCENTED);
    assert!(cleared.location().file().is_none());
    assert!(cleared.location().line_col().is_some());
}

#[test]
fn a_fixed_location_stays_one_pointer_beyond_its_span() {
    let mut error = type_error(ErrorLocation::from_span(Span::new(12, 19)));
    error.locate_in(Some(Path::new("a.cl")), ACCENTED);
    assert_eq!(std::mem::size_of_val(error.location()), 16);
}
