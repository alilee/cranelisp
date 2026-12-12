//! An embedded schema with a stale grammar and a nonempty ADT layout.
use cranelisp_platform::*;
static HOST: HostContext = HostContext::new();
pub extern "C" fn inspect(_: CLAdt<Token>) -> CLIO<CLInt> {
    CLIO::pure(CLInt::from(7))
}
declare_platform! {
    name: "schema-stale",
    version: "0.1.0",
    host: HOST,
    schema: include_str!("stale.platform-schema"),
    adts: [Token => "stale/Token"],
    functions: [inspect {
        cl_name: "inspect", sig: "(Fn [stale/Token] (primitives/IO primitives/Int))",
        doc: "Stale schema load probe", params: [token],
        scheduling: SchedulingClass::Commutative,
    }]
}
