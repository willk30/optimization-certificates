#!/usr/bin/env bash
# Clean-room replay of teorth/optimizationproblems PR #413 (C_59 = K_2 < 0.302825279490987594822*).
# Layer 1: independent exact verifiers (Python stdlib + C99/GMP) and red-team controls.
# Layer 2: Lean 4 kernel audit of Jac0xb/c59a-bidisc-bohr-lean @ cc352bb.
# Read-only with respect to GitHub: nothing is pushed or posted.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
PIN=cc352bb1933f15db0ffee7ba0632c93d5b154bb2
MATHLIB_CACHE="${MATHLIB_CACHE:-$HERE/../../lean_fc/.lake/packages}"
GMP_PREFIX="${GMP_PREFIX:-/opt/homebrew}"
fail() { echo "REPLAY FAIL: $*"; exit 1; }

echo "== Layer 1a: verify_stdlib.py (pure stdlib, zero floats)"
python3 -I verify_stdlib.py | tee verify_stdlib.out
grep -q "VERDICT verify_stdlib: ALL CHECKS PASS" verify_stdlib.out || fail stdlib

echo "== Layer 1b: verify_c_gmp.c (C99 + GMP, different algorithm)"
cc -std=c99 -O2 -Wall -Wextra -I"$GMP_PREFIX/include" verify_c_gmp.c -L"$GMP_PREFIX/lib" -lgmp -o verify_c_gmp
./verify_c_gmp all | tee verify_c_gmp.out
grep -q "VERDICT verify_c_gmp: ALL CHECKS PASS" verify_c_gmp.out || fail cgmp

echo "== Layer 1c: Python vs C integer agreement (SUM_LB / SUM_UB, all 4 cases)"
diff <(grep -oE "SUM_(LB|UB)=[0-9]+" verify_stdlib.out) <(grep -oE "SUM_(LB|UB)=[0-9]+" verify_c_gmp.out) \
  || fail "python/C disagreement"
echo "EXACT AGREEMENT: $(grep -cE 'SUM_(LB|UB)=' verify_c_gmp.out) bound integers identical"

echo "== Layer 1d: red-team controls"
python3 -I controls.py | tee controls.out
grep -q "VERDICT controls: ALL CONTROLS BEHAVE AS EXPECTED" controls.out || fail controls

echo "== Layer 2a: upstream clone + pinned commit"
if [ ! -d upstream_lean/.git ]; then
  git clone -q https://github.com/Jac0xb/c59a-bidisc-bohr-lean upstream_lean
fi
git -C upstream_lean checkout -q "$PIN"
[ "$(git -C upstream_lean rev-parse HEAD)" = "$PIN" ] || fail "commit"
[ -z "$(git -C upstream_lean status --porcelain)" ] || fail "upstream tree dirty"

echo "== Layer 2b: SHA-256 vs PR #413"
check() { local got; got=$(shasum -a 256 "upstream_lean/$1" | cut -d' ' -f1); [ "$got" = "$2" ] && echo "OK $1 $got" || fail "hash $1 $got"; }
check C59a.lean                    1eec9f2a811ccc1c6dc8ae261a5c99cfb572f93f3f7f2c4fb3708c4fea80d08a
check c59a_world_record_cert.json  e47a1534f2d0ec46c1f618c7e0d88b5930c6e9719ea56b6cca7a46cac65192b5
check certify_c59a_world_record.py b778a3219ac9428f817db51f697fc9a8a2a31387205e1f079e2c1d9bd2362420
check ProofAudit.lean              7e216276b986ec9f5ca9e47469743bf04e6a6a73f19613a9dea7834b492d138e
(cd upstream_lean && shasum -a 256 -c SHA256SUMS)

echo "== Layer 2c: forbidden-construct scan on upstream Lean sources (comments stripped)"
python3 -I - <<'PYEOF' || fail "forbidden constructs"
import re, sys
bad = re.compile(r"\b(sorry|admit|axiom|native_decide|ofReduceBool|trustCompiler|implemented_by|unsafe|partial|csimp|opaque|extern|macro|elab|syntax|notation|run_cmd|#eval)\b")
hits = []
for f in ["upstream_lean/C59a.lean"]:
    src = open(f).read()
    code = re.sub(r"/-.*?-/", lambda m: re.sub(r"[^\n]", " ", m.group(0)), src, flags=re.S)
    code = re.sub(r"--[^\n]*", "", code)
    for i, line in enumerate(code.split("\n"), 1):
        if bad.search(line): hits.append((f, i, line.strip()))
    opts = sorted(set(re.findall(r"set_option\s+(\S+)", code)))
    print(f, "code hits:", hits, "| set_option keys:", opts)
sys.exit(1 if hits or opts != ["maxRecDepth"] else 0)
PYEOF
echo "(raw grep incl. comments, for the record:)"
grep -nwE "sorry|axiom|native_decide|partial" upstream_lean/C59a.lean || true

echo "== Layer 2d: upstream witness tables == my clean-room floor tables"
python3 -I - <<'EOF'
import re, importlib.util
from math import isqrt
src = open('upstream_lean/C59a.lean').read()
spec = importlib.util.spec_from_file_location("vs", "verify_stdlib.py"); vs = importlib.util.module_from_spec(spec); spec.loader.exec_module(vs)
def table(name):
    import ast
    return ast.literal_eval(re.search(r'private def ' + name + r' : List \(List ℕ\) :=\s*(\[.*?\]\])', src, re.S).group(1))
def mine(L, T, N, rn, rd, scale):
    g, D = vs.herglotz_coeffs(L, T, N); B = vs.gn2(D)
    return [[isqrt((vs.gn2(g[(j, d-j)]) * scale * scale * rn**(2*d)) // (B**d * rd**(2*d))) for j in range(d//2+1)] for d in range(1, N+1)]
ok = table('rows56') == mine(10**12, 1226959270039, 56, 302825279490987594822, 10**21, 10**26) and \
     table('rows44') == mine(10**9, 1226959270, 44, 3028252794909876, 10**16, 10**21)
print("upstream rows56/rows44 identical to my independent floor tables:", ok)
assert ok
EOF

echo "== Layer 2e: definitions vs Patel [P2026] (pinned 27464dce)"
if [ -f p2026_ref/EndToEnd.lean ]; then
  diff <(sed -n '26,57p' p2026_ref/EndToEnd.lean) <(sed -n '25,56p' upstream_lean/C59a.lean) && echo "BYTE-IDENTICAL definition block"
fi

echo "== Layer 2f: lake build (Lean v4.33.1, Mathlib v4.33.1 @ 0df444a3)"
if [ ! -d upstream_lean/.lake/packages/mathlib ] && [ -d "$MATHLIB_CACHE/mathlib" ]; then
  mkdir -p upstream_lean/.lake && cp -Rc "$MATHLIB_CACHE" upstream_lean/.lake/packages
fi
(cd upstream_lean && lake build) | tail -3
echo "== Layer 2g: upstream ProofAudit.lean"
(cd upstream_lean && lake env lean ProofAudit.lean) | tee ProofAudit.out
grep -q C59A_PROOF_AUDIT_PASS ProofAudit.out || fail proofaudit
echo "== Layer 2h: my AuditCheck.lean"
(cd upstream_lean && lake env lean ../AuditCheck.lean) 2>&1 | tee AuditCheck.out
if grep -qiE "error|sorry|warning" AuditCheck.out; then fail auditcheck; fi
[ "$(grep -c 'depends on axioms' AuditCheck.out)" -eq 14 ] || fail "axiom report count"
python3 -I -c '
import re,sys
s=open("AuditCheck.out").read()
sets=[set(x.replace(" ","").replace("\n","").split(",")) for x in re.findall(r"depends on axioms: \[([^\]]*)\]", s)]
ok=len(sets)==14 and all(t <= {"propext","Classical.choice","Quot.sound"} for t in sets)
print("axiom sets all within {propext, Classical.choice, Quot.sound}:", ok); sys.exit(0 if ok else 1)' || fail "non-standard axiom"
echo "== Layer 2i: leanchecker replay of module C59a"
(cd upstream_lean && lake env leanchecker C59a) && echo "leanchecker C59a: OK"
echo "== Layer 2j: upstream stdlib certifier (read-only compare mode)"
python3 -I upstream_lean/certify_c59a_world_record.py | tail -3
[ -z "$(git -C upstream_lean status --porcelain)" ] || fail "upstream tree modified by replay"

echo "REPLAY COMPLETE: HOLDS"
