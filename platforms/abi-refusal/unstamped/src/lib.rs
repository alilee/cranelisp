#[unsafe(export_name = "cranelisp_platform_manifest_abi-probe")]
pub extern "C" fn entry() -> ! {
    eprintln!("ABI_PROBE_ENTRY_ENTERED");
    std::process::exit(97);
}
