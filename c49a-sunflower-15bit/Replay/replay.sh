#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B verify.py
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
for name in direct pairs
do
  "${CXX:-c++}" -O3 -std=c++17 -Wall -Wextra -Werror "$name.cpp" -o "$temp/$name"
  "$temp/$name" > "$temp/$name.txt"
  cmp counts.txt "$temp/$name.txt"
done
echo 'PASS all 4096 counts agree in Python and both C++ programs'
