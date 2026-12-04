//! Module evidence for `disasm_host` (condition 44, C-DISASM-WHOLE): host
//! disassembly continues past bytes the decoder cannot read as an
//! instruction, so a function with inline data still shows through its `ret`,
//! and nothing is reported beyond the requested buffer.

use super::disasm_host;

const BASE: u64 = 0x1000;

/// `(address, mnemonic)` of every line `disasm_host` produced.
fn decoded(code: &[u8]) -> Vec<(u64, String)> {
    let text = disasm_host(code, BASE).expect("host disassembly succeeds");
    text.lines()
        .map(|line| {
            let mut fields = line.split('\t');
            let addr = fields.next().expect("address field");
            let addr = u64::from_str_radix(addr.trim_start_matches("0x"), 16)
                .unwrap_or_else(|e| panic!("bad address in {line:?}: {e}"));
            let mnemonic = fields.next().expect("mnemonic field").to_string();
            (addr, mnemonic)
        })
        .collect()
}

/// The last decoded line is the `ret` occupying the buffer's final bytes, and
/// no line lies outside the buffer.
fn assert_reaches_final_ret(code: &[u8], ret_len: u64) {
    let lines = decoded(code);
    let end = BASE + code.len() as u64;
    assert!(
        lines.iter().all(|(addr, _)| (BASE..end).contains(addr)),
        "every line lies within the requested range: {lines:?}"
    );
    assert_eq!(
        lines.last(),
        Some(&(end - ret_len, "ret".to_string())),
        "disassembly reaches the final ret: {lines:?}"
    );
}

fn words(ws: &[u32]) -> Vec<u8> {
    ws.iter().flat_map(|w| w.to_le_bytes()).collect()
}

// Subject: the shape Cranelift emits for a 64-bit constant — `ldr x4, <lit>`,
// a branch over the literal, the 8-byte literal itself, then the epilogue.
#[cfg(target_arch = "aarch64")]
#[test]
fn disasm_continues_past_inline_literal_to_ret() {
    let code = words(&[
        0x5800_0044, // ldr x4, #+8
        0x1400_0003, // b #+12
        0xdead_beef, // literal, low word (not an instruction)
        0xffff_ffff, // literal, high word (not an instruction)
        0xd65f_03c0, // ret
    ]);
    assert_reaches_final_ret(&code, 4);
}

// Control: straight-line code with no data decodes through ret.
#[cfg(target_arch = "aarch64")]
#[test]
fn disasm_without_literal_reaches_ret() {
    let code = words(&[
        0xd280_0020, // mov x0, #1
        0xd65f_03c0, // ret
    ]);
    assert_reaches_final_ret(&code, 4);
}

// Subject: a byte that is not an instruction in 64-bit mode (0x06, `push es`
// is invalid there) between a nop and the ret.
#[cfg(target_arch = "x86_64")]
#[test]
fn disasm_continues_past_undecodable_byte_to_ret() {
    assert_reaches_final_ret(&[0x90, 0x06, 0xc3], 1);
}

// Control: straight-line code with no data decodes through ret.
#[cfg(target_arch = "x86_64")]
#[test]
fn disasm_without_data_reaches_ret() {
    assert_reaches_final_ret(&[0x90, 0xc3], 1);
}
