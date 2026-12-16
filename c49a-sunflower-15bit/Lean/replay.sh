#!/bin/sh
set -eu
cd "$(dirname "$0")"
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
mkdir "$temp/C49a"
export LEAN_PATH="$temp:${LEAN_PATH:-}"
lean --version
for mod in C49a/Defs C49a/Gluing C49a/Asymptotics C49a/Trie C49a/Sound Walk States Parameters Vector Growth Data Check Result Audit
do
 echo "Checking $mod"
 lean -j 3 -o "$temp/$mod.olean" "$mod.lean" >"$temp/$mod.log" 2>&1 || { cat "$temp/$mod.log"; exit 1; }
 cat "$temp/$mod.log"
done
for pair in 'Check Walk49.Data.labels' 'Check Walk49.Data.sizes' 'Result Walk49.stack_bound' 'Audit Audit49.restated'
do
 set -- $pair
 grep -Fqx "'$2' depends on axioms: [propext, Classical.choice, Quot.sound]" "$temp/$1.log"
done
echo 'PASS four-state theorem, fresh definitions and kernel axiom checks'
