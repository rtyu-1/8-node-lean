#!/usr/bin/env bash
# Run in a checkout with the pinned toolchain and dependencies available.
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

lake build
lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v K33e 2>&1 | tee "$work/replay.log"

# A file omitted from the import graph should fail verification too.
{
  echo K33e
  find K33e -name '*.lean' -print | sed 's/\.lean$//;s:/:.:g'
} | sort > "$work/modules"
awk '/^replaying K33e(\.|$)/ {print $2}' "$work/replay.log" | sort > "$work/checked"
diff -u "$work/modules" "$work/checked"
echo "Verified $(wc -l < "$work/checked" | tr -d ' ') Lean modules."
