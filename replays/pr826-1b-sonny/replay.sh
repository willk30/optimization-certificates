#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
python3 "$here/verify.py" "$PWD"
export LEAN_PATH=$(python3 -c "import os;print(os.pathsep.join(os.path.abspath(p) for p in os.environ['LEAN_PATH'].split(os.pathsep)))")
cd "$here"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:$LEAN_PATH"
for m in Restate TightScalar TightRegime TightEndpoints TightReject TightSoundness TightLeaves TightResult; do
  echo "Building $m"
  lean -j 3 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true -o "$tmp/$m.olean" "$m.lean" > "$tmp/$m.log" 2>&1 || { cat "$tmp/$m.log";exit 1; }
  if grep -E 'uses .sorry.|sorryAx' "$tmp/$m.log"; then exit 1; fi
  case "$m" in
    Restate) expected=11;;
    TightResult) expected=3;;
    TightEndpoints|TightReject) expected=1;;
    *) continue;;
  esac
  grep 'depends on axioms:' "$tmp/$m.log"
  test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$tmp/$m.log")" = "$expected"
done
echo "PASS original statements, exact endpoint and negative control"
