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
fn transfer<T: CLAdtType>(owned: CLOwned<CLAdt<T>>) -> CLAdt<T> {
    let value = *owned;
    std::mem::forget(owned);
    value
}
pub extern "C" fn make_red(_: CLInt) -> CLIO<CLAdt<Shade>> {
    CLIO::effect(|| transfer(CLAdt::<Shade>::construct(0, &[])))
}
pub extern "C" fn make_tint(n: CLInt) -> CLIO<CLAdt<Shade>> {
    CLIO::effect(move || transfer(CLAdt::<Shade>::construct(1, &[i64::from(n)])))
}
pub extern "C" fn named_number(n: CLAdt<Named>) -> CLIO<CLInt> {
    let owned = n.into_owned_consuming();
    CLIO::effect(move || owned.read_field("n"))
}
pub extern "C" fn boxed_number(b: CLAdt<Boxed>) -> CLIO<CLInt> {
    let owned = b.into_owned_consuming();
    CLIO::effect(move || {
        let child: CLAdt<Named> = owned.read_field("child");
        child.read_field("n")
    })
}

declare_platform! {
    name: "adt-probe",
    version: "0.1.0",
    host: HOST,
    schema: include_str!("probe.platform-schema"),
    adts: [Shade => "probe/Shade", Named => "probe/Named", Boxed => "probe/Boxed"],
    functions: [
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
    ]
}
