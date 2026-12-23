use cranelisp_platform::*;
static HOST: HostContext = HostContext::new();
pub extern "C" fn one() -> CLIO<CLInt> { CLIO::effect(|| CLInt::from(1i64)) }
pub extern "C" fn two() -> CLIO<CLInt> { CLIO::effect(|| CLInt::from(2i64)) }
#[cfg(not(feature = "reversed"))]
declare_platform! { name: "swap", version: "0.1.0", host: HOST, functions: [one { cl_name: "one", sig: "(Fn [] (primitives/IO primitives/Int))", doc: "swap probe", params: [], scheduling: SchedulingClass::Sequential, }, two { cl_name: "two", sig: "(Fn [] (primitives/IO primitives/Int))", doc: "swap probe", params: [], scheduling: SchedulingClass::Sequential, }] }
#[cfg(feature = "reversed")]
declare_platform! { name: "swap", version: "0.1.0", host: HOST, functions: [two { cl_name: "two", sig: "(Fn [] (primitives/IO primitives/Int))", doc: "swap probe", params: [], scheduling: SchedulingClass::Sequential, }, one { cl_name: "one", sig: "(Fn [] (primitives/IO primitives/Int))", doc: "swap probe", params: [], scheduling: SchedulingClass::Sequential, }] }
