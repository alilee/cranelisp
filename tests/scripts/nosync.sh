#!/usr/bin/env bash
# Nextest setup script: make disk syncs no-ops for the tests that the filter in
# .config/nextest.toml selects, and for the compilers they start. A test cannot
# observe a sync, since only a power cut shows a missing one, and each costs
# several milliseconds on a slow disk. tests/sync_mode.rs proves both modes.
set -euo pipefail

# LD_PRELOAD is Linux's. Elsewhere every test keeps real syncs.
[[ "$(uname -s)" == Linux && -n "${NEXTEST_ENV:-}" ]] || exit 0

out="$PWD/target/nosync"
library="$out/libnosync.so"
source=tests/scripts/nosync.c
if [[ ! -e "$library" || "$source" -nt "$library" ]]; then
  mkdir -p "$out"
  # Another run may have the old library mapped, so it is replaced, not rewritten.
  cc -shared -fPIC -O1 -o "$library.$$" "$source"
  mv -f "$library.$$" "$library"
fi
printf 'LD_PRELOAD=%s\n' "$library" >> "$NEXTEST_ENV"
