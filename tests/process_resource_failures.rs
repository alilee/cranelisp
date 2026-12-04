//! C-ALLOC observes the allocation-error report; C-PROBE fences large frames.
mod helpers;
use helpers::e2e::{CrOutput, Cranelisp};
use std::os::unix::process::ExitStatusExt;
use std::time::Duration;

fn execute(source: &str, mode: &str, input: &str) -> CrOutput {
    let cr = Cranelisp::new()
        .user(source)
        .timeout(Duration::from_secs(20));
    match mode {
        "run" => cr.run("user.cl").output(),
        "link" => cr.link_then_run("user.cl").output(),
        _ => {
            let stages: Vec<_> = input.lines().map(helpers::e2e::Stage::Line).collect();
            cr.staged_output(&stages)
        }
    }
}

#[cfg(target_os = "linux")]
fn allocation_failure(mode: &str) {
    // A total limit of 256 MiB bounds the margin above the passing control
    // by 256 MiB without estimating its private allocator requirements.
    let limit = 256 * 1024 * 1024;
    let program = |n| {
        format!(
            "(import [primitives [*]])\n(defn grow [n s] (if (eq-i64 n 0) (str-len s) (grow (sub-i64 n 1) (str-concat s s))))\n(defn main [] (pure (let [n (grow {n} \"a\")] 7)))\n"
        )
    };
    let invoke = |n| {
        let cr = Cranelisp::new()
            .user(&program(n))
            .address_space_limit(limit)
            .timeout(Duration::from_secs(20));
        if mode == "link" {
            cr.link_then_run("user.cl").output()
        } else {
            cr.run("user.cl").output()
        }
    };
    let control = invoke(20);
    assert_eq!(
        control.status.code(),
        Some(7),
        "limit maintenance: {mode}, {limit}: {}{}",
        control.stdout,
        control.stderr
    );
    let out = invoke(40);
    eprintln!(
        "C-ALLOC {mode} limit={limit}, status={}, stderr={}",
        out.status, out.stderr
    );
    assert_ne!(
        out.status.signal(),
        Some(libc::SIGKILL),
        "OS kill is outside allocation failure evidence"
    );
    assert_ne!(out.status.code(), Some(0));
    let re = regex::Regex::new(r"^memory allocation of [0-9]+ bytes failed$").unwrap();
    let stderr = out.linked_stderr.as_deref().unwrap_or(&out.stderr);
    assert_eq!(
        stderr.lines().filter(|line| re.is_match(line)).count(),
        1,
        "{mode}: cause report: {stderr}"
    );
}

// spec: spec/12-runtime.md §12.7.5; design/intrinsics/process-lifecycle.md §1.10 — C-ALLOC Run.
#[cfg(target_os = "linux")]
#[test]
fn s126_allocation_failure_run_names_cause() {
    allocation_failure("run");
}

// spec: spec/12-runtime.md §12.7.5; design/intrinsics/process-lifecycle.md §1.10 — C-ALLOC linked executable only.
#[cfg(target_os = "linux")]
#[test]
fn s126_allocation_failure_link_names_cause() {
    allocation_failure("link");
}

fn big_definition(elements: usize) -> String {
    let words = (0..elements)
        .map(|i| format!("(primitives/add-i64 n {i})"))
        .collect::<Vec<_>>()
        .join(" ");
    format!(
        "(defn big [n] (if (primitives/eq-i64 n 0) 0 (let [v [{words}]] (primitives/add-i64 (primitives/vec-len v) (big (primitives/sub-i64 n 1))))))\n"
    )
}

fn frame_bytes(disassembly: &str) -> usize {
    #[cfg(target_arch = "aarch64")]
    {
        let re = regex::Regex::new(r"mov\s+x16,\s*#(?:0x([0-9a-fA-F]+)|([0-9]+))").unwrap();
        let allocation = regex::Regex::new(r"sub\s+sp,\s*sp,\s*x16\b").unwrap();
        let lines: Vec<_> = disassembly.lines().collect();
        let cap = lines
            .windows(2)
            .find_map(|pair| {
                allocation
                    .is_match(pair[1])
                    .then(|| re.captures(pair[0]))
                    .flatten()
            })
            .unwrap_or_else(|| {
                panic!("fixture maintenance: spill allocation not found: {disassembly}")
            });
        let spill = if let Some(hex) = cap.get(1) {
            usize::from_str_radix(hex.as_str(), 16).unwrap()
        } else {
            cap[2].parse().unwrap()
        };
        // Six register-pair saves precede this spill allocation.
        spill + 96
    }
    #[cfg(target_arch = "x86_64")]
    {
        let re = regex::Regex::new(r"sub\s+rsp,\s*(?:0x([0-9a-fA-F]+)|([0-9]+))").unwrap();
        let cap = re.captures(disassembly).expect(disassembly);
        if let Some(hex) = cap.get(1) {
            usize::from_str_radix(hex.as_str(), 16).unwrap()
        } else {
            cap[2].parse().unwrap()
        }
    }
}

fn probe_before_allocation(disassembly: &str) -> Option<&str> {
    #[cfg(target_arch = "aarch64")]
    let (probe, allocation) = (r"(?:str|stur)\s+wzr,\s*\[sp", r"sub\s+sp,\s*sp,\s*x16\b");
    // Cranelift's x86-64 loop touches [rsp - page] before adjusting rsp.
    // This arm has not been executed on x86-64.
    #[cfg(target_arch = "x86_64")]
    let (probe, allocation) = (r"(?:test|mov)\s+.*\[rsp", r"sub\s+rsp,");
    let allocation = regex::Regex::new(allocation).unwrap().find(disassembly)?;
    let probe = regex::Regex::new(probe).unwrap();
    disassembly[..allocation.start()]
        .lines()
        .find(|line| probe.is_match(line))
}

// spec: design/backend/backend.md §7.9 — C-PROBE clause 4 reader detects absent or late stores.
#[cfg(target_arch = "aarch64")]
#[test]
fn s126_probe_reader_requires_store_before_allocation() {
    let store = "str wzr, [sp, x16]\n";
    assert!(
        probe_before_allocation("stur wzr, [sp]\nmov x16, #0x2540\nsub sp, sp, x16\n").is_some()
    );
    let allocation = "mov x16, #0x4de0\nsub sp, sp, x16\n";
    assert!(probe_before_allocation(&format!("{store}{allocation}")).is_some());
    assert!(probe_before_allocation(allocation).is_none());
    assert!(probe_before_allocation(&format!("{allocation}{store}")).is_none());
}

// spec: design/backend/backend.md §7.9 — frame maintenance reads allocation, not probe offsets.
#[cfg(target_arch = "aarch64")]
#[test]
fn s126_frame_reader_ignores_probe_loop_offset() {
    for allocation in ["0x5000", "20480"] {
        let disassembly = format!(
            "0x00:\tmov\tx16, #0\n0x04:\tstr\twzr, [sp, x16]\n\
             0x08:\tmov\tx16, #{allocation}\n0x0c:\tsub\tsp, sp, x16\n"
        );
        assert_eq!(frame_bytes(&disassembly), 20480 + 96);
    }
}

fn large_frame(elements: usize, mode: &str) {
    let defs = big_definition(elements);
    let source = format!(
        "{defs}(defn main [] (primitives/pure (primitives/sub-i64 (big 3) {})))\n",
        3 * elements - 7
    );
    let control = execute(&source, mode, "(big 3)\n/disasm big\n");
    if mode == "repl" {
        assert!(
            control.status.success(),
            "{}{}",
            control.stdout,
            control.stderr
        );
        assert!(
            control
                .stdout
                .contains(&format!(":primitives/Int {}", 3 * elements)),
            "{}",
            control.stdout
        );
        let probe = probe_before_allocation(&control.stdout).unwrap_or_else(|| {
            panic!(
                "C-PROBE clause 4: no probe store before frame allocation:\n{}",
                control.stdout
            )
        });
        eprintln!("C-PROBE {elements}: first probe={probe}");
        let frame = frame_bytes(&control.stdout);
        eprintln!(
            "C-PROBE {} {elements}: frame={frame}",
            std::env::consts::ARCH
        );
        assert!(
            frame >= if elements == 1200 { 8192 } else { 16385 },
            "fixture maintenance: frame {frame}"
        );
    } else {
        assert_eq!(
            control.status.code(),
            Some(7),
            "{mode}: {}{}",
            control.stdout,
            control.stderr
        );
        if mode == "link" {
            assert!(control.linked_execution_elapsed.is_some());
        }
    }
    let source = format!("{defs}(defn main [] (primitives/pure (big 1000000)))\n");
    let subject = execute(&source, mode, "(big 1000000)\n");
    eprintln!(
        "C-PROBE {mode}, {elements}: signal={:?}",
        subject.status.signal()
    );
    assert!(
        subject.status.signal().is_some(),
        "{mode}: exhaustion must signal: {}{}",
        subject.stdout,
        subject.stderr
    );
    if mode == "link" {
        assert!(subject.linked_execution_elapsed.is_some());
    }
    if mode == "repl" {
        assert!(
            !subject.stdout.contains(":primitives/Int "),
            "value delivered: {}",
            subject.stdout
        );
    }
}

// spec: design/backend/backend.md §7.9 — C-PROBE 1200 elements, run.
#[test]
fn s126_large_frame_1200_run() {
    large_frame(1200, "run");
}

// spec: design/backend/backend.md §7.9 — C-PROBE 1200 elements, link.
#[test]
fn s126_large_frame_1200_link() {
    large_frame(1200, "link");
}

// spec: design/backend/backend.md §7.9 — C-PROBE 1200 elements, repl.
#[test]
fn s126_large_frame_1200_repl() {
    large_frame(1200, "repl");
}

// spec: design/backend/backend.md §7.9 — C-PROBE 2500 elements, run.
#[test]
fn s126_large_frame_2500_run() {
    large_frame(2500, "run");
}

// spec: design/backend/backend.md §7.9 — C-PROBE 2500 elements, link.
#[test]
fn s126_large_frame_2500_link() {
    large_frame(2500, "link");
}

// spec: design/backend/backend.md §7.9 — C-PROBE 2500 elements, repl.
#[test]
fn s126_large_frame_2500_repl() {
    large_frame(2500, "repl");
}
