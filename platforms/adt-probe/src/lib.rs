//! ADT boundary probes allocated by tests/plan/s127-evidence-delta.md §19.65.
use cranelisp_platform::*;
static HOST: HostContext = HostContext::new();

pub extern "C" fn tag_borrowed(s: CLAdt<Shade>) -> CLIO<CLInt> {
    // Intentionally omit release: isolate tag reading from capture destruction.
    CLIO::effect(move || CLInt::from(i64::from(s.read_tag())))
}
pub extern "C" fn tag_captured(s: CLAdt<Shade>) -> CLIO<CLInt> {
    let owned = s.into_owned_consuming();
    CLIO::effect(move || CLInt::from(i64::from(owned.read_tag())))
}
pub extern "C" fn make_red(_: CLInt) -> CLIO<CLAdt<Shade>> {
    CLIO::effect(|| CLAdt::<Shade>::construct(0, &[]).into_raw())
}
pub extern "C" fn make_tint(n: CLInt) -> CLIO<CLAdt<Shade>> {
    CLIO::effect(move || CLAdt::<Shade>::construct(1, &[i64::from(n)]).into_raw())
}
/// `probe/Named` and `probe/Inner` are products: their word is always a block.
fn named_n(named: CLAdt<Named>) -> CLInt {
    let CLAdtView::Block(named) = named.view() else {
        unreachable!("probe/Named has no field-less variant")
    };
    named.read_field("n")
}
pub extern "C" fn named_number(n: CLAdt<Named>) -> CLIO<CLInt> {
    let owned = n.into_owned_consuming();
    CLIO::effect(move || named_n(*owned))
}
pub extern "C" fn boxed_number(b: CLAdt<Boxed>) -> CLIO<CLInt> {
    let owned = b.into_owned_consuming();
    CLIO::effect(move || {
        let CLAdtView::Block(boxed) = owned.view() else {
            unreachable!("probe/Boxed has no field-less variant")
        };
        named_n(boxed.read_field("child"))
    })
}

pub struct MaybeNamed;
impl CLAdtType for MaybeNamed {
    const TYPE_NAME: &'static str = "(probe/Maybe probe/Named)";
}
pub struct BigInt;
impl CLAdtType for BigInt {
    const TYPE_NAME: &'static str = "(probe/Big primitives/Int)";
}
pub extern "C" fn big_tag(s: CLAdt<BigInt>) -> CLIO<CLInt> {
    // Omit release to isolate the word reader from capture destruction.
    CLIO::effect(move || CLInt::from(i64::from(s.read_tag())))
}
pub struct WideInt;
impl CLAdtType for WideInt {
    const TYPE_NAME: &'static str = "(probe/Wide primitives/Int)";
}
pub extern "C" fn wide_tag(s: CLAdt<WideInt>) -> CLIO<CLInt> {
    let owned = s.into_owned_consuming();
    CLIO::effect(move || CLInt::from(i64::from(owned.read_tag())))
}
pub extern "C" fn make_wide_1024(_: CLInt) -> CLIO<CLAdt<WideInt>> {
    CLIO::effect(|| CLAdt::<WideInt>::construct(1024, &[]).into_raw())
}
pub extern "C" fn make_big_1024(_: CLInt) -> CLIO<CLAdt<BigInt>> {
    CLIO::effect(|| CLAdt::<BigInt>::construct(1024, &[]).into_raw())
}
pub extern "C" fn pure_red(_: CLInt) -> CLIO<CLAdt<Shade>> {
    CLIO::pure(CLAdt::<Shade>::construct(0, &[]).into_raw())
}
pub extern "C" fn pure_tint(n: CLInt) -> CLIO<CLAdt<Shade>> {
    CLIO::pure(CLAdt::<Shade>::construct(1, &[i64::from(n)]).into_raw())
}
pub struct Ghost;
impl CLAdtType for Ghost {
    const TYPE_NAME: &'static str = "probe/Ghost";
}
pub extern "C" fn tone_of(p: CLAdt<Painted>) -> CLIO<CLInt> {
    let CLAdtView::Block(painted) = p.view() else {
        unreachable!("probe/Painted has no field-less variant")
    };
    let tone: CLOwned<CLAdt<Tone>> = painted.own_field("tone");
    CLIO::effect(move || CLInt::from(i64::from(tone.read_tag())))
}
pub extern "C" fn inner_after_outer(p: CLAdt<Outer>) -> CLIO<CLInt> {
    let parent = p.into_owned_consuming();
    let CLAdtView::Block(outer) = parent.view() else {
        unreachable!("probe/Outer has no field-less variant")
    };
    let child: CLOwned<CLAdt<Inner>> = outer.own_field("child");
    drop(parent);
    CLIO::effect(move || {
        let CLAdtView::Block(inner) = child.view() else {
            unreachable!("probe/Inner has no field-less variant")
        };
        inner.read_field("n")
    })
}
pub extern "C" fn maybe_number(p: CLAdt<MaybeNamed>) -> CLIO<CLInt> {
    let parent = p.into_owned_consuming();
    CLIO::effect(move || match parent.view() {
        CLAdtView::Tag(_) => CLInt::from(0),
        CLAdtView::Block(just) => named_n(just.read_field("Just.child")),
    })
}
pub extern "C" fn ghost_number(p: CLAdt<Ghost>) -> CLIO<CLInt> {
    let owned = p.into_owned_consuming();
    CLIO::effect(move || {
        let _keep = &owned;
        CLInt::from(43)
    })
}

declare_platform! {
    name: "adt-probe",
    version: "0.1.0",
    host: HOST,
    schema: include_str!("probe.platform-schema"),
    adts: [Shade => "probe/Shade", Named => "probe/Named", Boxed => "probe/Boxed", Tone => "probe/Tone", Painted => "probe/Painted", Inner => "probe/Inner", Outer => "probe/Outer"],
    functions: [
        wide_tag {
            cl_name: "wide-tag",
            sig: "(Fn [(probe/Wide primitives/Int)] (primitives/IO primitives/Int))",
            doc: "Sum representation boundary probe: wide-tag",
            params: [value],
            scheduling: SchedulingClass::Commutative,
        },
        make_wide_1024 {
            cl_name: "make-wide-1024",
            sig: "(Fn [primitives/Int] (primitives/IO (probe/Wide primitives/Int)))",
            doc: "Sum representation boundary probe: make-wide-1024",
            params: [value],
            scheduling: SchedulingClass::Commutative,
        },
        make_big_1024 {
            cl_name: "make-big-1024",
            sig: "(Fn [primitives/Int] (primitives/IO (probe/Big primitives/Int)))",
            doc: "Sum representation boundary probe: make-big-1024",
            params: [value],
            scheduling: SchedulingClass::Commutative,
        },
        pure_red {
            cl_name: "pure-red",
            sig: "(Fn [primitives/Int] (primitives/IO probe/Shade))",
            doc: "Sum representation boundary probe: pure-red",
            params: [value],
            scheduling: SchedulingClass::Commutative,
        },
        pure_tint {
            cl_name: "pure-tint",
            sig: "(Fn [primitives/Int] (primitives/IO probe/Shade))",
            doc: "Sum representation boundary probe: pure-tint",
            params: [value],
            scheduling: SchedulingClass::Commutative,
        },

        big_tag {
            cl_name: "big-tag",
            sig: "(Fn [(probe/Big primitives/Int)] (primitives/IO primitives/Int))",
            doc: "Generic field-less constructor tag boundary probe",
            params: [s],
            scheduling: SchedulingClass::Commutative,
        },
        tag_borrowed {
            cl_name: "tag-borrowed",
            sig: "(Fn [probe/Shade] (primitives/IO primitives/Int))",
            doc: "S127 ADT boundary probe: tag-borrowed",
            params: [s],
            scheduling: SchedulingClass::Commutative,
        },
        tag_captured {
            cl_name: "tag-captured",
            sig: "(Fn [probe/Shade] (primitives/IO primitives/Int))",
            doc: "S127 ADT boundary probe: tag-captured",
            params: [s],
            scheduling: SchedulingClass::Commutative,
        },
        make_red {
            cl_name: "make-red",
            sig: "(Fn [primitives/Int] (primitives/IO probe/Shade))",
            doc: "S127 ADT boundary probe: make-red",
            params: [n],
            scheduling: SchedulingClass::Commutative,
        },
        make_tint {
            cl_name: "make-tint",
            sig: "(Fn [primitives/Int] (primitives/IO probe/Shade))",
            doc: "S127 ADT boundary probe: make-tint",
            params: [n],
            scheduling: SchedulingClass::Commutative,
        },
        named_number {
            cl_name: "named-number",
            sig: "(Fn [probe/Named] (primitives/IO primitives/Int))",
            doc: "S127 ADT boundary probe: named-number",
            params: [n],
            scheduling: SchedulingClass::Commutative,
        },
        boxed_number {
            cl_name: "boxed-number",
            sig: "(Fn [probe/Boxed] (primitives/IO primitives/Int))",
            doc: "S127 ADT boundary probe: boxed-number",
            params: [b],
            scheduling: SchedulingClass::Commutative,
        },
        tone_of {
            cl_name: "tone-of",
            sig: "(Fn [probe/Painted] (primitives/IO primitives/Int))",
            doc: "ADT ownership boundary probe: tone-of",
            params: [value],
            scheduling: SchedulingClass::Commutative,
        },
        inner_after_outer {
            cl_name: "inner-after-outer",
            sig: "(Fn [probe/Outer] (primitives/IO primitives/Int))",
            doc: "ADT ownership boundary probe: inner-after-outer",
            params: [value],
            scheduling: SchedulingClass::Commutative,
        },
        maybe_number {
            cl_name: "maybe-number",
            sig: "(Fn [(probe/Maybe probe/Named)] (primitives/IO primitives/Int))",
            doc: "ADT ownership boundary probe: maybe-number",
            params: [value],
            scheduling: SchedulingClass::Commutative,
        },
        ghost_number {
            cl_name: "ghost-number",
            sig: "(Fn [probe/Named] (primitives/IO primitives/Int))",
            doc: "ADT ownership boundary probe: ghost-number",
            params: [value],
            scheduling: SchedulingClass::Commutative,
        },
    ]
}
