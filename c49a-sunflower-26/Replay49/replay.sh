#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
"${CXX:-c++}" -std=c++17 -O3 direct.cpp -o "$out/count"
"$out/count" > "$out/triples"
python3 -B verify.py "$out/triples"
python3 -B ceiling.py
python3 -B history.py
python3 -B edge_bound.py
