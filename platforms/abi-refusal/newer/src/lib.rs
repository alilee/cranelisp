#[unsafe(export_name = "__cranelisp_abi_version_abi-probe")]
pub static ABI_STAMP: u32 = 999;

#[unsafe(export_name = "cranelisp_platform_manifest_abi-probe")]
pub extern "C" fn entry() -> ! {
    eprintln!("ABI_PROBE_ENTRY_ENTERED");
    std::process::exit(97);
}
