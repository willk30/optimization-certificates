#!/usr/bin/env python3
"""Comment-stripped scan of the Lean sources for forbidden tokens."""
import re, sys, pathlib

TOKENS = ["sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by",
          "partial", "extern", "ofReduceBool", "decide_eq_true_native"]

def strip(src: str) -> str:
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth > 0:
            if src.startswith("-/", i):
                depth -= 1; i += 2
            else:
                i += 1
            continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append('""'); i = j + 1; continue
        out.append(src[i]); i += 1
    return "".join(out)

files = sorted(pathlib.Path("C94").glob("*.lean")) + [pathlib.Path("C94.lean"), pathlib.Path("ProofAudit.lean")]
hits = 0
for f in files:
    code = strip(f.read_text())
    for tok in TOKENS:
        for m in re.finditer(r"\b" + tok + r"\b", code):
            line = code[:m.start()].count("\n") + 1
            print(f"{f}:{line}: {tok}")
            hits += 1
print(f"scanned {len(files)} files, {hits} forbidden-token hits")
sys.exit(1 if hits else 0)
