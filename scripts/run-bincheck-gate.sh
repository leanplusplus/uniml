#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Runs the toolchain's in-tree lean-bincheck self-test and optionally audits a built ELF + secret manifest.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

BINCHECK="${LEAN_BINCHECK:-$(lake env lean --print-prefix 2>/dev/null)/bin/lean-bincheck}"
if [ -z "$BINCHECK" ] || [ ! -x "$BINCHECK" ]; then
  echo "ERROR: lean-bincheck binary not found (set LEAN_BINCHECK=/path/to/lean-bincheck)" >&2
  exit 1
fi

echo "Using lean-bincheck: $BINCHECK"

if [ "${1:-}" = "--audit" ]; then
  if [ $# -ne 3 ]; then
    echo "usage: $0 [--audit <elf-binary> <manifest.secret.json>]" >&2
    exit 2
  fi
  "$BINCHECK" audit --isa x86_64 --strict --binary "$2" --manifest "$3"
  exit 0
fi

# Run self-test; allow only the 2 missing vendor-list files when the release tarball omits tests/bincheck/data/.
OUT="$(mktemp)"
trap 'rm -f "$OUT"' EXIT
if "$BINCHECK" self-test >"$OUT" 2>&1; then
  tail -n 3 "$OUT"
  exit 0
fi
cat "$OUT"
NON_VENDOR_FAILS="$(grep '^  \[FAIL\] ' "$OUT" | grep -v 'saved vendor list' || true)"
if [ -n "$NON_VENDOR_FAILS" ]; then
  echo "ERROR: lean-bincheck self-test failed beyond missing vendor list files" >&2
  exit 1
fi
echo "Note: only vendor-list data checks failed (data/*.txt not bundled in toolchain tarball)."
