use cranelisp_platform::*;
static HOST: HostContext = HostContext::new();
declare_platform! {
    name: "abi-probe",
    version: "0.1.0",
    host: HOST,
    functions: []
}
