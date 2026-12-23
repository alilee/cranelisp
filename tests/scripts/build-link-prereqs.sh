#!/usr/bin/env bash
# Nextest setup-script: build the `--link` / platform e2e prerequisites.
#
# WHY THIS EXISTS
# ---------------
# The `--link` and platform e2e tests invoke the `cranelisp` binary as a
# subprocess; that binary, on its `--link` path, links three workspace
# members it does NOT have a Cargo dependency edge to:
#
#   * `cranelisp-exe-bundle`  -> target/debug/libcranelisp_exe_bundle.a
#   * `cranelisp-stdio`       -> target/debug/libcranelisp_stdio.{rlib,so}
#   * `cranelisp-test-capture`-> target/debug/libcranelisp_test_capture.{rlib,so}
#   * `cranelisp-shapes`      -> target/debug/libcranelisp_shapes.{rlib,so}  (ADT platform fixture)
#   * `cranelisp-adt-probe`   -> target/debug/libcranelisp_adt_probe.{rlib,so} (S127 ADT boundary probes)
#   * `cranelisp-pool-demo`   -> target/debug/libcranelisp_pool_demo.{rlib,so}  (blocking capacity leaf; S95 slice-3 nt-reactor-e2e)
#   * `cranelisp-async-demo`  -> target/debug/libcranelisp_async_demo.{rlib,so}  (poll-shape reactor leaf; nt-reactor-e2e)
#   * `cranelisp-poll-pool`   -> target/debug/libcranelisp_poll_pool.{rlib,so}  (poll-shape CAPACITY leaf; S96 nt-reactor-e2e)
#   * `cranelisp-web`          -> target/debug/libcranelisp_web.{rlib,so}  (HTTP platform; exemplar/platforms/web)
#
# It resolves them AT RUNTIME by scanning `target/debug/` (see
# `src/exe.rs::find_bundle_lib` / `find_platform_rlibs` and
# `src/platform.rs::resolve_platform_path`). Because nothing in the
# dependency graph references these crates, a plain `cargo nextest run`
# never compiles them: nextest builds test targets + their transitive
# deps, and these crates are leaf workspace members with no test targets.
# The result is a clean-tree `--link` failure:
#
#   error: codegen error: could not find libcranelisp_exe_bundle.a
#
# This script makes the prerequisite build a deterministic, once-per-run
# step that nextest runs BEFORE any test in the default profile. One
# `cargo build -p ...` invocation builds all five into `target/debug`
# in the dev profile -- exactly the profile + directory the `--link`
# runtime path scans. No manual protocol, no stale artifacts.
#
# Cheap when already built: cargo no-ops in ~0.02s.
set -euo pipefail

# Single-ABI cutover (S96, §6.8.0): the `concurrency` feature is RETIRED, so
# `async-demo` and `poll-pool` (poll-shape leaves) no longer feature-unify a
# distinct `cranelisp-platform` variant — they build in the SAME invocation as the
# blocking platforms (one ABI, one platform build graph). No separate invocation.
cargo build \
  -p cranelisp-exe-bundle \
  -p cranelisp-stdio \
  -p cranelisp-test-capture \
  -p cranelisp-shapes \
  -p cranelisp-abi-newer \
  -p cranelisp-abi-unstamped \
  -p cranelisp-abi-compatible \
  -p cranelisp-adt-probe \
  -p cranelisp-boom \
  -p cranelisp-pool-demo \
  -p cranelisp-web \
  -p cranelisp-async-demo \
  -p cranelisp-poll-pool

# File isolation and provider isolation are independent suite fences.
if [[ -n "${NEXTEST_ENV:-}" ]]; then
  printf '%s\n' 'CRANELISP_NO_ENV=1' 'CRANELISP_AGENT_PROVIDER=' >> "$NEXTEST_ENV"
fi

# Isolated test-only workspace: the DLL is load-only and has no rlib link edge.
cargo build --offline --manifest-path platforms/function-types/Cargo.toml --target-dir target
for name in fnparam fnresult fnfield fngood; do
  for ext in so dylib; do
    if [[ -f "target/debug/libcranelisp_function_types.$ext" ]]; then
      cp "target/debug/libcranelisp_function_types.$ext" "target/debug/libcranelisp_$name.$ext"
    fi
  done
done

# Stale schema fixture owns an isolated manifest, like function-types.
cargo build --offline --manifest-path platforms/schema-stale/Cargo.toml --target-dir target

# S130 platform-key discriminator: same public name, reversed effect slots.
cargo build --offline --manifest-path tests/fixtures/platform-swap/Cargo.toml --target-dir target/s130-swap-first
cargo build --offline --manifest-path tests/fixtures/platform-swap/Cargo.toml --features reversed --target-dir target/s130-swap-second
