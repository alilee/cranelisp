//! Fault guard for forcing platform Effect thunks
//! (`design/intrinsics/process-lifecycle.md` §1.8; a Rust panic is caught
//! DLL-side, `design/arch/bounded-contexts.md` §5).
//!
//! The IO trampoline (`crate::io`) forces platform Effect thunks via
//! `cranelisp_platform::call_effect_thunk`. A fault in foreign platform code —
//! a Rust panic OR a hardware trap (SIGFPE/SIGILL/SIGBUS/SIGSEGV) — must NOT
//! die by a raw signal; it must end the process with a dispatch-fault report.
//! This module provides the force-site guard [`force_effect_thunk_protected`]
//! and the trap guard [`run_trap_guarded`] it runs the platform call under.
//!
//! ## Two faults, two catch sites
//!
//! **Rust panics are caught DLL-side, NOT here.** A platform `cdylib` statically
//! links its own panic runtime; a `panic!` inside the DLL unwinds with the DLL's
//! runtime and CANNOT be caught by a host `catch_unwind` (a foreign unwind
//! reaching the host aborts). So the panic catch lives in the DLL-monomorphised
//! `CLIO::effect*` thunk wrapper (`cranelisp-platform`), which converts a caught
//! panic into an `EffectOutcome` value (`fault_cause` non-null) carried back
//! across the C-ABI. This guard simply **reads** that signal: a non-null
//! `fault_cause` ⇒ a dispatch fault; there is nothing host-side to catch.
//!
//! **Hardware traps are still caught here.** A genuine SIGSEGV/FPE/ILL/BUS from
//! foreign C code is process-global (delivered to the faulting thread regardless
//! of which cdylib raised it), so the host `sigsetjmp`/signal-handler half still
//! recovers it across the DLL boundary. The handler is installed once per
//! process and never restored; only the calling thread's armed jump context
//! changes per call (`design/intrinsics/process-lifecycle.md` §1.8). (A Rust
//! null-deref lands as a non-unwinding panic caught DLL-side, not a SIGSEGV.)
//!
//! ## Why the machinery lives here
//!
//! BC §4b invariant 14 + §5 invariant 9 place the guard at the **single force
//! site** for every platform Effect in every mode (Principle 7 + Principle 6 —
//! one guard, not per-DLL). The force site is intrinsics-owned (the trampoline,
//! `crate::io`). It is the process's only writer of the trap dispositions: the
//! binary writes none (`src/expander/trap_dispositions_tests.rs`). The
//! machinery is `pub(crate)` — it is not a public-surface item.
//!
//! ## Outcome
//!
//! A fault ends the process through the terminator with the platform fn name
//! (read from the Effect node's backend-baked fourth field) and the cause
//! (`design/intrinsics/process-lifecycle.md` §1.1). Nothing is returned to a
//! host.

use crate::panic::{Fault, terminate};

/// Force a platform Effect thunk under fault protection.
///
/// Forces the thunk via `cranelisp_platform::call_effect_thunk` and returns the
/// resulting [`EffectOutcome`]'s value. Two fault paths end the process as a
/// dispatch fault naming `fn_name`:
/// - a **Rust panic** in the platform fn, caught DLL-side and signalled by a
///   non-null `EffectOutcome::fault_cause` (this guard reads the cause string);
/// - a **hardware trap** (SIGFPE/SIGILL/SIGBUS/SIGSEGV) from foreign C code,
///   recovered by [`run_trap_guarded`].
///
/// [`EffectOutcome`]: cranelisp_platform::EffectOutcome
///
/// `fn_name` is the cranelisp-level platform fn name (read by the caller from
/// the Effect node's baked field-3, or `"<unknown>"` when the handle is null).
///
/// # Safety
/// `thunk_ptr` must be the live thunk word of an `Effect` node built by
/// `CLIO::effect*`, borrowed for this call while the caller holds a counted
/// reference to that node — the contract `cranelisp_platform::call_effect_thunk`
/// requires. The thunk is intact after the call, whatever its outcome.
pub(crate) unsafe fn force_effect_thunk_protected(thunk_ptr: i64, fn_name: &str) -> i64 {
    // A panic raised inside a platform DLL is caught by the DLL's own runtime
    // and returned as an `EffectOutcome`; a foreign unwind never reaches here.
    //
    // SAFETY: the caller guarantees a live, borrowed thunk whose node it
    // holds; the call returns an EffectOutcome.
    let outcome = run_trap_guarded(|| unsafe { cranelisp_platform::call_effect_thunk(thunk_ptr) });
    match outcome {
        // Clean force OR DLL-caught panic — distinguished by fault_cause.
        Ok(eo) => {
            if eo.fault_cause.is_null() {
                eo.value
            } else {
                // Faulted DLL-side: read the DLL-owned (session-leaked) UTF-8
                // panic-cause bytes from the EffectOutcome C-string.
                // SAFETY: a non-null fault_cause points at `fault_len` valid
                // UTF-8 bytes owned by the DLL for the session (§5 invariant 6).
                let cause = unsafe {
                    let bytes = std::slice::from_raw_parts(eo.fault_cause, eo.fault_len);
                    String::from_utf8_lossy(bytes).into_owned()
                };
                terminate(Fault::Dispatch {
                    fn_name,
                    cause: &cause,
                })
            }
        }
        // Hardware trap recovered via the signal/sigsetjmp half.
        Err(trap) => terminate(Fault::Dispatch {
            fn_name,
            cause: &trap.cause(),
        }),
    }
}

/// The trap signal that ended a [`run_trap_guarded`] extent.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct TrapSignal(libc::c_int);

impl TrapSignal {
    /// The dispatch-fault cause text for this signal.
    fn cause(self) -> String {
        match self.0 {
            libc::SIGFPE => "arithmetic exception (division by zero)".to_string(),
            libc::SIGILL => "illegal instruction".to_string(),
            libc::SIGBUS => "bus error".to_string(),
            libc::SIGSEGV => "segmentation fault".to_string(),
            sig => format!("signal {sig}"),
        }
    }
}

/// Run `f` under the trap guard: return its value, or the trap signal that
/// interrupted it (`design/intrinsics/process-lifecycle.md` §1.8).
///
/// The first call in the process installs the guard's handler for the four trap
/// signals; no later call writes a disposition. Each call arms only the calling
/// thread, for the extent of `f`, by publishing a jump context held in its own
/// frame, and restores the thread's previous context on return, so a nested
/// call leaves its caller armed. A trap on a thread with no armed context is
/// forwarded to the action the install found.
///
/// `f` must not unwind: a panic leaves through this frame with the context
/// restored, but `f`'s frames are not a supported jump target.
#[inline(never)]
pub(crate) fn run_trap_guarded<T>(f: impl FnOnce() -> T) -> Result<T, TrapSignal> {
    install();
    let mut context: SigJmpBuf = [0; std::mem::size_of::<SigJmpBuf>()];
    let context: *mut SigJmpBuf = &mut context;
    let _extent = ArmedExtent {
        previous: ARMED_CONTEXT.get(),
    };
    // SAFETY: sigsetjmp/siglongjmp recover from hardware traps without unwinding
    // through the platform `extern "C"` frames (which would be UB). sigsetjmp
    // saves the execution context in this frame; the handler's siglongjmp
    // returns here with the signal number. Nothing read after the jump is
    // written between the two returns.
    let sig = unsafe { sigsetjmp(context, 1) };
    if sig != 0 {
        return Err(TrapSignal(sig));
    }
    ARMED_CONTEXT.set(context);
    Ok(f())
}

// ---------------------------------------------------------------------------
// sigsetjmp/siglongjmp FFI and the process-wide trap handler.
//
// The disposition is process state, installed once; the jump context is thread
// state, armed per call (`process-lifecycle.md` §1.8).
// ---------------------------------------------------------------------------

// On macOS/aarch64, sigjmp_buf is 196 bytes (jmp_buf + signal mask). We use a
// conservatively sized array; the exact layout is opaque.
#[cfg(target_os = "macos")]
type SigJmpBuf = [u8; 196];

#[cfg(not(target_os = "macos"))]
type SigJmpBuf = [u8; 256]; // Conservative fallback for other platforms.

unsafe extern "C" {
    /// POSIX sigsetjmp: save execution context and optionally signal mask.
    /// Returns 0 on direct call, a non-zero value (from siglongjmp) on return.
    ///
    /// On glibc/musl `sigsetjmp` is a header macro, not a linkable symbol — the
    /// real function is `__sigsetjmp(env, savemask)` (same signature). macOS
    /// exports a real `sigsetjmp`, so the redirect is Linux-only.
    #[cfg_attr(target_os = "linux", link_name = "__sigsetjmp")]
    fn sigsetjmp(env: *mut SigJmpBuf, savesigs: libc::c_int) -> libc::c_int;

    /// POSIX siglongjmp: restore execution context saved by sigsetjmp.
    fn siglongjmp(env: *mut SigJmpBuf, val: libc::c_int) -> !;
}

/// The signals the guard recovers.
const TRAP_SIGNALS: [libc::c_int; 4] = [libc::SIGFPE, libc::SIGILL, libc::SIGBUS, libc::SIGSEGV];

static INSTALL: std::sync::Once = std::sync::Once::new();

/// The action each of [`TRAP_SIGNALS`] had before the install, in that order.
/// It is recorded before any handler is installed, so the handler always finds
/// it. A process writer that changes an action between the record and the
/// install is not seen; nothing in this crate does.
static PREVIOUS_ACTIONS: std::sync::OnceLock<[libc::sigaction; 4]> = std::sync::OnceLock::new();

std::thread_local! {
    /// The calling thread's armed jump context, or null. Const-initialized with
    /// no destructor, so the handler's read is a plain thread-local load.
    static ARMED_CONTEXT: std::cell::Cell<*mut SigJmpBuf> =
        const { std::cell::Cell::new(std::ptr::null_mut()) };
}

/// One call's armed extent: restores the thread's previous context on exit.
struct ArmedExtent {
    previous: *mut SigJmpBuf,
}

impl Drop for ArmedExtent {
    fn drop(&mut self) {
        ARMED_CONTEXT.set(self.previous);
    }
}

/// Install the handler for the process, once. Every later call does nothing
/// (`process-lifecycle.md` §1.8).
pub(crate) fn install() {
    INSTALL.call_once(install_trap_handlers);
}

/// Record every signal's current action, then install the handler for each, so
/// the handler finds the action it replaced from the moment it is installed.
fn install_trap_handlers() {
    let _ = PREVIOUS_ACTIONS.set(TRAP_SIGNALS.map(current_action));
    TRAP_SIGNALS.into_iter().for_each(install_trap_handler);
}

/// The action installed for `sig`, read without changing it.
fn current_action(sig: libc::c_int) -> libc::sigaction {
    // SAFETY: a null new action makes `sigaction` a pure query into `action`.
    unsafe {
        let mut action: libc::sigaction = std::mem::zeroed();
        libc::sigaction(sig, std::ptr::null(), &mut action);
        action
    }
}

/// Install the guard's handler for `sig`.
fn install_trap_handler(sig: libc::c_int) {
    // SAFETY: a zeroed `sigaction` with an empty mask, a valid `SA_SIGINFO`
    // handler and valid flags is a well-formed argument.
    unsafe {
        let mut action: libc::sigaction = std::mem::zeroed();
        action.sa_sigaction = trap_handler as *const () as libc::sighandler_t;
        action.sa_flags = libc::SA_SIGINFO | libc::SA_ONSTACK;
        libc::sigemptyset(&mut action.sa_mask);
        libc::sigaction(sig, &action, std::ptr::null_mut());
        #[cfg(test)]
        if let Some(hook) = AFTER_HANDLER_INSTALL.get() {
            hook(sig);
        }
    }
}

/// A test hook run on the installing thread just after the handler for each
/// signal is installed, to deliver a signal inside the install.
#[cfg(test)]
static AFTER_HANDLER_INSTALL: std::sync::OnceLock<fn(libc::c_int)> = std::sync::OnceLock::new();

/// The process-wide handler for [`TRAP_SIGNALS`], in order: a trap on a thread
/// with an armed context disarms it and jumps there; an unarmed trap that is
/// stack exhaustion ends the process with its one line, on its signal; any
/// other trap is not the runtime's and is forwarded
/// (`process-lifecycle.md` §1.8, §1.9). Everything it reaches is
/// async-signal-safe.
extern "C" fn trap_handler(
    sig: libc::c_int,
    info: *mut libc::siginfo_t,
    context: *mut libc::c_void,
) {
    let armed = ARMED_CONTEXT.replace(std::ptr::null_mut());
    if !armed.is_null() {
        // SAFETY: `armed` is the context of a `run_trap_guarded` frame still on
        // this thread's stack; its extent ends only after clearing the slot.
        unsafe { siglongjmp(armed, sig) };
    }
    // SAFETY: the kernel passes a valid `siginfo_t` and `ucontext_t` to an
    // `SA_SIGINFO` handler, or null pointers, which the reads tolerate.
    let (fault, stack_pointer) =
        unsafe { (fault_address(info), interrupted_stack_pointer(context)) };
    #[cfg(test)]
    let stack_pointer =
        stack_pointer.filter(|_| !CLASSIFICATION_REMOVED.load(std::sync::atomic::Ordering::SeqCst));
    match classify_unarmed_trap(sig, fault, stack_pointer) {
        UnarmedTrap::StackExhausted => {
            crate::panic::report_stack_exhaustion();
            die_by_default_action(sig);
        }
        UnarmedTrap::NotTheRuntimes => forward_unarmed_trap(sig, info, context),
    }
}

/// A test plant: the handler reads no stack pointer, so no trap is classified
/// as exhaustion (the detection proof of `process-lifecycle.md` §1.9).
#[cfg(test)]
static CLASSIFICATION_REMOVED: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

/// How far from the interrupted stack pointer, below or above it, a fault
/// still counts as stack exhaustion (`process-lifecycle.md` §1.9). A frame
/// larger than this whose first touch lands outside it is a missed report,
/// forwarded like any other unarmed trap.
const EXHAUSTION_WINDOW: usize = 64 * 1024;

/// What an unarmed trap is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum UnarmedTrap {
    /// The thread ran out of stack: the runtime reports it.
    StackExhausted,
    /// Anything else: the action the install replaced decides.
    NotTheRuntimes,
}

/// Classify an unarmed trap from the trap alone. A `SIGSEGV` or `SIGBUS` whose
/// fault address lies within [`EXHAUSTION_WINDOW`] of the interrupted stack
/// pointer is exhaustion: the stack around the stack pointer is mapped, so a
/// fault next to it is a fault on the region that ends the stack. With no
/// readable stack pointer nothing is exhaustion.
fn classify_unarmed_trap(
    sig: libc::c_int,
    fault_address: usize,
    stack_pointer: Option<usize>,
) -> UnarmedTrap {
    let near_the_stack_pointer = |sp: usize| fault_address.abs_diff(sp) <= EXHAUSTION_WINDOW;
    if (sig == libc::SIGSEGV || sig == libc::SIGBUS)
        && stack_pointer.is_some_and(near_the_stack_pointer)
    {
        UnarmedTrap::StackExhausted
    } else {
        UnarmedTrap::NotTheRuntimes
    }
}

/// The faulting address of a delivered trap, or 0 when there is none.
///
/// # Safety
/// `info` is null or the kernel's `siginfo_t` for this delivery.
unsafe fn fault_address(info: *const libc::siginfo_t) -> usize {
    if info.is_null() {
        0
    } else {
        // SAFETY: a non-null `info` is the kernel's siginfo for this delivery.
        unsafe { (*info).si_addr() as usize }
    }
}

/// The stack pointer of the interrupted thread, read from the signal context,
/// on the targets whose context layout this crate knows.
///
/// # Safety
/// `context` is null or the kernel's `ucontext_t` for this delivery.
unsafe fn interrupted_stack_pointer(context: *const libc::c_void) -> Option<usize> {
    if context.is_null() {
        return None;
    }
    // SAFETY: a non-null `context` is the delivery's `ucontext_t`.
    unsafe { stack_pointer_in(context) }
}

#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
unsafe fn stack_pointer_in(context: *const libc::c_void) -> Option<usize> {
    // SAFETY: the caller passes the delivery's `ucontext_t`.
    Some(unsafe { (*(context as *const libc::ucontext_t)).uc_mcontext.sp } as usize)
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
unsafe fn stack_pointer_in(context: *const libc::c_void) -> Option<usize> {
    // SAFETY: the caller passes the delivery's `ucontext_t`.
    let context = unsafe { &*(context as *const libc::ucontext_t) };
    Some(context.uc_mcontext.gregs[libc::REG_RSP as usize] as usize)
}

/// The leading fields of Darwin's 64-bit `ucontext_t`, which `libc` does not
/// declare; its machine context is reached through a pointer.
#[cfg(target_os = "macos")]
#[repr(C)]
#[allow(
    dead_code,
    reason = "fields fix the layout; only the machine context is read"
)]
struct DarwinUcontext {
    uc_onstack: libc::c_int,
    uc_sigmask: u32,
    uc_stack: libc::stack_t,
    uc_link: *mut libc::c_void,
    uc_mcsize: usize,
    uc_mcontext: *const DarwinMcontext,
}

/// The leading fields of Darwin's arm64 machine context: the exception state,
/// then the thread state up to its stack pointer.
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[repr(C)]
#[allow(dead_code, reason = "fields fix the layout; only `sp` is read")]
struct DarwinMcontext {
    exception_state: [u64; 2],
    x: [u64; 29],
    fp: u64,
    lr: u64,
    sp: u64,
}

/// The leading fields of Darwin's x86-64 machine context: the exception state,
/// then the thread state up to its stack pointer.
#[cfg(all(target_os = "macos", target_arch = "x86_64"))]
#[repr(C)]
#[allow(dead_code, reason = "fields fix the layout; only `sp` is read")]
struct DarwinMcontext {
    exception_state: [u64; 2],
    rax_to_rbp: [u64; 7],
    sp: u64,
}

#[cfg(all(
    target_os = "macos",
    any(target_arch = "aarch64", target_arch = "x86_64")
))]
unsafe fn stack_pointer_in(context: *const libc::c_void) -> Option<usize> {
    // SAFETY: the caller passes the delivery's `ucontext_t`, whose machine
    // context pointer is valid for the delivery.
    unsafe {
        let mcontext = (*(context as *const DarwinUcontext)).uc_mcontext;
        if mcontext.is_null() {
            return None;
        }
        Some((*mcontext).sp as usize)
    }
}

#[cfg(not(any(
    all(
        target_os = "linux",
        any(target_arch = "aarch64", target_arch = "x86_64")
    ),
    all(
        target_os = "macos",
        any(target_arch = "aarch64", target_arch = "x86_64")
    ),
)))]
unsafe fn stack_pointer_in(_context: *const libc::c_void) -> Option<usize> {
    None
}

/// Restore `sig`'s default action and re-raise it. The raised signal is
/// blocked until the handler returns, then takes the default action, so the
/// process dies on the signal. The only disposition write after the install.
fn die_by_default_action(sig: libc::c_int) {
    // SAFETY: installing `SIG_DFL` and raising a signal are valid and
    // async-signal-safe.
    unsafe {
        let mut action: libc::sigaction = std::mem::zeroed();
        action.sa_sigaction = libc::SIG_DFL;
        libc::sigemptyset(&mut action.sa_mask);
        libc::sigaction(sig, &action, std::ptr::null_mut());
        libc::raise(sig);
    }
}

/// The size of the alternate signal stack the runtime gives a thread, above
/// one inaccessible guard page.
const ALTERNATE_STACK_SIZE: usize = 64 * 1024;

/// Give the calling thread an alternate signal stack if it has none, so the
/// handler can run when the thread exhausts its own (`process-lifecycle.md`
/// §1.9). For threads started outside a Rust runtime: a linked executable's
/// main thread and its worker pool. The stack lives as long as the process; a
/// failed mapping leaves the thread without one, so its exhaustion ends on the
/// signal with no line.
pub(crate) fn give_thread_alternate_stack() {
    // SAFETY: a null new stack makes `sigaltstack` a pure query; the mapping
    // and protection calls take their own results as arguments.
    unsafe {
        let mut current: libc::stack_t = std::mem::zeroed();
        if libc::sigaltstack(std::ptr::null(), &mut current) != 0
            || current.ss_flags & libc::SS_DISABLE == 0
        {
            return;
        }
        let page = libc::sysconf(libc::_SC_PAGESIZE) as usize;
        let mapping = libc::mmap(
            std::ptr::null_mut(),
            page + ALTERNATE_STACK_SIZE,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANON,
            -1,
            0,
        );
        if mapping == libc::MAP_FAILED {
            return;
        }
        libc::mprotect(mapping, page, libc::PROT_NONE);
        let stack = libc::stack_t {
            ss_sp: mapping.cast::<u8>().add(page).cast(),
            ss_flags: 0,
            ss_size: ALTERNATE_STACK_SIZE,
        };
        libc::sigaltstack(&stack, std::ptr::null_mut());
    }
}

/// Deliver an unarmed trap as the action the install replaced would have: call
/// a previous handler with the arguments it expects, ignore it if it was
/// ignored, and otherwise die on the signal by its default action.
fn forward_unarmed_trap(sig: libc::c_int, info: *mut libc::siginfo_t, context: *mut libc::c_void) {
    let previous = PREVIOUS_ACTIONS.get().and_then(|actions| {
        TRAP_SIGNALS
            .iter()
            .position(|trap| *trap == sig)
            .map(|index| actions[index])
    });
    match previous {
        Some(action) if action.sa_sigaction == libc::SIG_IGN => {}
        Some(action) if action.sa_sigaction != libc::SIG_DFL => {
            if action.sa_flags & libc::SA_SIGINFO != 0 {
                // SAFETY: an `SA_SIGINFO` action's handler has this signature.
                let handler: extern "C" fn(libc::c_int, *mut libc::siginfo_t, *mut libc::c_void) =
                    unsafe { std::mem::transmute(action.sa_sigaction) };
                handler(sig, info, context);
            } else {
                // SAFETY: a plain action's handler takes only the signal.
                let handler: extern "C" fn(libc::c_int) =
                    unsafe { std::mem::transmute(action.sa_sigaction) };
                handler(sig);
            }
        }
        _ => die_by_default_action(sig),
    }
}

/// The address of the guard's trap handler, as `sigaction` reports it.
#[cfg(test)]
fn trap_handler_address() -> libc::sighandler_t {
    trap_handler as *const () as libc::sighandler_t
}

#[cfg(test)]
mod tests;
