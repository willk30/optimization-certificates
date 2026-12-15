#!/bin/sh
# Run with the pinned Mathlib on LEAN_PATH. No prebuilt local proofs required.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/C49a"
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
export out
build () {
  echo "Checking $1"
  lean -j "${JOBS:-2}" -o "$out/$1.olean" "$1.lean" > "$out/$1.log" 2>&1 || {
    cat "$out/$1.log"
    exit 1
  }
  cat "$out/$1.log"
}
for mod in C49a/Defs C49a/Gluing C49a/CoreMasks C49a/Asymptotics Walk States Parameters Vector Growth Mask Sound Data Sizes Grid Index Routing BitProof Reduce Controls
do
  build "$mod"
done
cat <<'MODULES' | xargs -P "${PARALLEL:-1}" -n 1 sh -ec '
  echo "Checking $1"
  lean -j "${JOBS:-2}" -o "$out/$1.olean" "$1.lean" > "$out/$1.log" 2>&1 || {
    cat "$out/$1.log"
    exit 1
  }
  cat "$out/$1.log"
' _
Buckets
Belong
Unpack
MidLabels
HiLabels
Pairs0
Pairs1
Pairs2
Pairs3
Pairs4
Pairs5
Pairs6
Pairs7
Pairs8
Pairs9
Pairs10
Pairs11
Pairs12
Pairs13
Pairs14
MODULES
for mod in Verify Check Result Audit
do
  build "$mod"
done
for pair in 'Verify Walk49.Data.verified' 'Reduce Walk49.Fast.sound' 'Check Walk49.Data.labels' \
  'Result Walk49.stack_bound' 'Audit Audit49.restated'
do
  set -- $pair
  grep -Fxq "'$2' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/$1.log" || {
    echo "Unexpected axioms for $2" >&2
    exit 1
  }
done
echo "PASS 26-state theorem, fresh definitions, negative controls and axiom checks"
