#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/Erdos36UpperBound" "$out/SpikeErdos36"
export LEAN_PATH="$out:${LEAN_PATH:-}"
for m in Erdos36UpperBound/Defs Erdos36UpperBound/Kronecker Erdos36UpperBound/StepBridge Erdos36UpperBound/FermatNTT Erdos36UpperBound/DiscreteBridge Erdos36UpperBound/DirectConv Erdos36UpperBound/DirectConvZip SpikeErdos36/Data SpikeErdos36/Conv SpikeErdos36/Pairs SpikeErdos36/Main SpikeErdos36/Constant SpikeErdos36 NWStatement; do
  echo "Building $m"
  lean -j 3 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true -o "$out/$m.olean" "$m.lean" > "$out/$m.log" 2>&1 || { cat "$out/$m.log"; exit 1; }
  cat "$out/$m.log"
done
grep -Fxq "'Replay1b.recover' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/NWStatement.log"
echo "PASS 14 fresh modules and the continuous upper bound"
