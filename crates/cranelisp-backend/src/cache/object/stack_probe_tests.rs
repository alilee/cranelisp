//! Stack probes in emitted frames (`design/backend/backend.md` §7.9; safety
//! register row R23). Each row compiles through the production flags, in both
//! modes (`is_pic` false for the JIT, true for objects), and reads the
//! machine code through the crate's disassembler.

use std::sync::Arc;

use cranelift::prelude::*;
use cranelift_codegen::control::ControlPlane;
use cranelift_codegen::ir::{Function, UserFuncName};
use cranelift_codegen::isa::TargetIsa;
use cranelift_codegen::settings::{self, Configurable};

use super::{build_isa, finish_isa, isa_flags};

const MODES: [bool; 2] = [false, true];

/// Below one probe interval: no probe.
const SMALL_FRAME: u32 = 2 * 1024;
/// Two intervals: inside both targets' unroll limit.
const UNROLLED_FRAME: u32 = 8 * 1024;
/// Sixteen intervals: past both targets' unroll limit.
const LOOPED_FRAME: u32 = 64 * 1024;

/// How a function's machine code touches its frame before using it.
#[derive(Debug, PartialEq, Eq)]
enum ProbeShape {
    Absent,
    Unrolled { probes: usize },
    Loop,
}

/// The production flags with the probe planted off: the detection proof's
/// fault, and the baseline a sub-page frame must match byte for byte.
fn unprobed_isa(is_pic: bool) -> Arc<dyn TargetIsa> {
    let mut flags = isa_flags(is_pic).unwrap();
    flags.set("enable_probestack", "false").unwrap();
    finish_isa(flags).unwrap()
}

/// Machine code of a function whose frame holds one explicit slot of
/// `slot_bytes`, written and read so the slot is live.
fn frame_code(isa: &dyn TargetIsa, slot_bytes: u32) -> Vec<u8> {
    let mut sig = Signature::new(isa.default_call_conv());
    sig.returns.push(AbiParam::new(types::I64));
    let mut func = Function::with_name_signature(UserFuncName::user(0, 0), sig);
    let mut fctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fctx);
    let slot = b.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        slot_bytes,
        3,
    ));
    let block = b.create_block();
    b.switch_to_block(block);
    b.seal_block(block);
    let v = b.ins().iconst(types::I64, 7);
    b.ins().stack_store(v, slot, 0);
    let r = b.ins().stack_load(types::I64, slot, 0);
    b.ins().return_(&[r]);
    b.finalize();

    let mut ctx = cranelift_codegen::Context::for_function(func);
    ctx.compile(isa, &mut ControlPlane::default())
        .expect("frame fixture compiles");
    ctx.compiled_code().unwrap().code_buffer().to_vec()
}

/// Classify the probe sequence Cranelift 0.116 emits (`gen_inline_probestack`
/// per target): each probe stores a register to the lowered stack pointer;
/// the loop form stores at a register offset from `sp` (aarch64) or compares
/// `rsp` against its bound in `r11` (x86-64).
fn probe_shape(code: &[u8]) -> ProbeShape {
    let disasm = crate::disasm_host(code, 0).expect("host disassembly");
    let insns: Vec<(&str, &str)> = disasm
        .lines()
        .map(|line| {
            let mut fields = line.split('\t').skip(1);
            (
                fields.next().unwrap_or(""),
                fields.next().unwrap_or("").trim(),
            )
        })
        .collect();

    #[cfg(target_arch = "aarch64")]
    let (is_probe, is_loop) = (
        |m: &str, ops: &str| matches!(m, "str" | "stur") && ops.starts_with("wzr, [sp"),
        |m: &str, ops: &str| matches!(m, "str" | "stur") && ops.starts_with("wzr, [sp, x"),
    );
    #[cfg(target_arch = "x86_64")]
    let (is_probe, is_loop) = (
        |m: &str, ops: &str| m == "mov" && ops == "dword ptr [rsp], esp",
        |m: &str, ops: &str| m == "cmp" && ops == "rsp, r11",
    );

    if insns.iter().any(|&(m, ops)| is_loop(m, ops)) {
        return ProbeShape::Loop;
    }
    match insns.iter().filter(|&&(m, ops)| is_probe(m, ops)).count() {
        0 => ProbeShape::Absent,
        probes => ProbeShape::Unrolled { probes },
    }
}

// spec: design/backend/backend.md §7.9 — build_isa sets the three probe flags in both modes
#[test]
fn build_isa_enables_inline_probes_at_four_kib() {
    for is_pic in MODES {
        let isa = build_isa(is_pic).unwrap();
        let flags = isa.flags();
        assert!(flags.enable_probestack(), "is_pic={is_pic}");
        assert_eq!(
            flags.probestack_strategy(),
            settings::ProbestackStrategy::Inline,
            "is_pic={is_pic}"
        );
        assert_eq!(flags.probestack_size_log2(), 12, "is_pic={is_pic}");
    }
}

// spec: design/backend/backend.md §7.9 — an 8 KiB frame carries the unrolled probe
#[test]
fn eight_kib_frame_is_probed_unrolled() {
    for is_pic in MODES {
        let isa = build_isa(is_pic).unwrap();
        assert_eq!(
            probe_shape(&frame_code(&*isa, UNROLLED_FRAME)),
            ProbeShape::Unrolled { probes: 2 },
            "is_pic={is_pic}"
        );
    }
}

// spec: design/backend/backend.md §7.9 — a 64 KiB frame carries the probe loop
#[test]
fn sixty_four_kib_frame_is_probed_by_loop() {
    for is_pic in MODES {
        let isa = build_isa(is_pic).unwrap();
        assert_eq!(
            probe_shape(&frame_code(&*isa, LOOPED_FRAME)),
            ProbeShape::Loop,
            "is_pic={is_pic}"
        );
    }
}

// spec: design/backend/backend.md §7.9 — a frame under a page pays nothing
#[test]
fn sub_page_frame_is_byte_identical_to_unprobed() {
    for is_pic in MODES {
        let probed = frame_code(&*build_isa(is_pic).unwrap(), SMALL_FRAME);
        let unprobed = frame_code(&*unprobed_isa(is_pic), SMALL_FRAME);
        assert_eq!(probed, unprobed, "is_pic={is_pic}");
        assert_eq!(probe_shape(&probed), ProbeShape::Absent, "is_pic={is_pic}");
    }
}

// spec: design/backend/backend.md §7.9 — R23 detection proof: with the probe
// planted off, the classifier the rows above rely on reports no probe for the
// large frames, so those rows fail on an unprobed ISA
#[test]
fn probe_rows_detect_planted_unprobed_isa() {
    for is_pic in MODES {
        let isa = unprobed_isa(is_pic);
        assert!(!isa.flags().enable_probestack(), "is_pic={is_pic}");
        for bytes in [SMALL_FRAME, UNROLLED_FRAME, LOOPED_FRAME] {
            assert_eq!(
                probe_shape(&frame_code(&*isa, bytes)),
                ProbeShape::Absent,
                "is_pic={is_pic}, frame={bytes}"
            );
        }
    }
}
