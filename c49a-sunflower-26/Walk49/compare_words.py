"""Optional comparison against the raw word lists, without importing a checker."""
import re
import sys
from pathlib import Path
from itertools import product

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
here = Path(__file__).resolve().parent
root = Path(sys.argv[1]) if len(sys.argv) > 1 else here / "../Replay49"
text = (here / "Data.lean").read_text()
words = {int(k): list(map(int, ns.split(","))) for k, ns in
         re.findall(r"^def w(\d+) : List ℕ := \[([\d, ]+)\]$", text, re.M)}
assert set(words) == set(range(120))
edges = {}
for line in (root / "edges26.txt").read_text().splitlines():
    i,j,label=map(int,line.split())
    assert (i,j) not in edges
    edges[i,j]=list(map(int, (root / (str(label)+".txt")).read_text().split()))
assert len(edges)==100
seen, count, boxes = set(), 0, 0
for i, j, chunk in re.findall(r"^  \| (\d+), (\d+) => \[(.+)\]$", text, re.M):
    key = (int(i), int(j))
    assert key not in seen
    seen.add(key)
    actual = []
    for row in chunk.split(", "):
        lo, m, h = map(int, re.fullmatch(r"⟨(\d+),w(\d+),w(\d+)⟩", row).groups())
        boxes += 1
        actual.extend(lo + (x << 4) + (y << 14) for x, y in product(words[m], words[h]))
    assert sorted(actual) == edges[key] == sorted(set(edges[key])), key
    count += len(actual)
assert seen == set(edges) and count == 1347397 and boxes == 1550
print("PASS", count, "edge-word pairs in", boxes, "boxes across", len(seen), "edges")
