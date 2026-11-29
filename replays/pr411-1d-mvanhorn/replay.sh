#!/usr/bin/env bash
# Single-command clean-room replay of teorth/optimizationproblems PR #411
# ([VH2026], C_{1d} <= 1.451305475292589, N = 819200 integer step function).
#
#   bash replay.sh            # reuse data/ if its SHA-256 is right, else download
#   FRESH=1 bash replay.sh    # force a fresh download
#
# Downloads ONLY the certificate data file. No code from the PR author is fetched or run.
set -euo pipefail
cd "$(dirname "$0")"
HERE="$(pwd)"
PY="${PY:-/usr/bin/python3}"
CC="${CC:-cc}"
GMP_PREFIX="${GMP_PREFIX:-$(brew --prefix gmp 2>/dev/null || echo /opt/homebrew)}"
CERT_URL="https://raw.githubusercontent.com/mvanhorn/beat-alphaevolve/8762e317c15136115d8a176bd8bb405a76ad0263/c1d_signed_autocorrelation/c1d_upper_n819200.json.gz"
ZENODO_URL="https://zenodo.org/api/records/24573271/files/c1d_upper_n819200.json.gz/content"
SHA_EXPECT="d6cad1be8a0d898be77a51ea0e27267770ab8f34f7db8f88702349dbaf4dd7a4"
CERT="data/c1d_upper_n819200.json.gz"
TIMEFORMAT='%R'
mkdir -p data zenodo_copy logs bin controls logs/controls

step() { printf '\n=== %s ===\n' "$*"; }

step "1. fetch certificate data (data file only)"
if [[ "${FRESH:-0}" == 1 || ! -f "$CERT" ]] || [[ "$(shasum -a 256 "$CERT" | cut -d' ' -f1)" != "$SHA_EXPECT" ]]; then
  rm -f "$CERT"
  curl -sSfL -m 300 -o "$CERT" "$CERT_URL"
fi
GOT="$(shasum -a 256 "$CERT" | cut -d' ' -f1)"
echo "sha256($CERT) = $GOT"
[[ "$GOT" == "$SHA_EXPECT" ]] || { echo "SHA-256 MISMATCH"; exit 1; }
echo "SHA-256 matches PR #411: $SHA_EXPECT"
if curl -sSfL -m 300 -o zenodo_copy/c1d_upper_n819200.json.gz "$ZENODO_URL" 2>/dev/null; then
  if cmp -s zenodo_copy/c1d_upper_n819200.json.gz "$CERT"; then
    echo "Zenodo 10.5281/zenodo.24573271 copy: BYTE-IDENTICAL to the GitHub copy" | tee logs/zenodo_check.txt
  else
    echo "Zenodo copy DIFFERS from GitHub copy" | tee logs/zenodo_check.txt; exit 1
  fi
else
  echo "Zenodo unreachable (non-fatal)" | tee logs/zenodo_check.txt
fi

step "2. build C verifier"
"$CC" --version | head -1
"$CC" -O3 -std=c99 -Wall -Wextra -o bin/verify_c_ntt verify_c_ntt.c \
  -I"$GMP_PREFIX/include" -L"$GMP_PREFIX/lib" -lgmp -lz

step "3. verifier #1: pure-stdlib Python Kronecker ($("$PY" -c 'import sys;print(sys.version.split()[0])'))"
T_PY=$( { time "$PY" -I verify_kronecker.py "$CERT" --expect-sha256 "$SHA_EXPECT" \
          --cvec-out logs/cvec_kron.txt > logs/kronecker_main.txt; } 2>&1 ) || true
cat logs/kronecker_main.txt; echo "wall_seconds=$T_PY" | tee logs/kronecker_wall.txt

step "4. verifier #2: C99 4-prime NTT + Garner CRT"
T_C=$( { time bin/verify_c_ntt "$CERT" --expect-sha256 "$SHA_EXPECT" > logs/c_ntt_main.txt; } 2>&1 ) || true
cat logs/c_ntt_main.txt; echo "wall_seconds=$T_C" | tee logs/c_ntt_wall.txt

step "5. bit-for-bit agreement of every shared quantity"
KEYS="FILE_SHA256 SHA256_MATCH N S MAX_ABS_V SUM_C_EQUALS_S2 MAX_C_SIGNED MIN_C_SIGNED MAX_ABS_C
DECIDING_KNOT_M DECIDING_KNOT_C DECIDING_KNOT_T ARGMAX_COUNT DIRECT_KNOT_SUM DIRECT_KNOT_SUM_MATCH
SCORE_NUM SCORE_DEN SCORE_DEC40_TRUNC NEAR_MAX_ABS_1E-10_COUNT NEAR_MAX_REL_1E-10_COUNT
NEAR_MAX_ABS_1E-10_SAMESIGN_COUNT C_VECTOR_SHA256 BOUND SCORE_LT_BOUND SCORE_LE_DECLARED_CLAIM
METADATA_CONSISTENT VERDICT"
: > logs/agreement.txt
AGREE=1
for k in $KEYS; do
  a="$(grep -E "^$k=" logs/kronecker_main.txt | head -1 | cut -d= -f2-)"
  b="$(grep -E "^$k=" logs/c_ntt_main.txt | head -1 | cut -d= -f2-)"
  if [[ -n "$a" && "$a" == "$b" ]]; then echo "SAME  $k=$a" >> logs/agreement.txt
  else echo "DIFF  $k: py=$a c=$b" >> logs/agreement.txt; AGREE=0; fi
done
cat logs/agreement.txt
[[ $AGREE == 1 ]] && echo "AGREEMENT: all $(echo $KEYS | wc -w | tr -d ' ') shared quantities identical" | tee -a logs/agreement.txt

step "6. compare with every quantitative claim in PR #411"
CLAIMS_RC=0
"$PY" -I - logs/kronecker_main.txt logs/c_ntt_main.txt > logs/claims_check.txt <<'EOF' || CLAIMS_RC=$?
import sys
claims = {
    "N": "819200",
    "MAX_ABS_V": "72057594037927928",
    "S": "293206822196766257848",
    "SCORE_NUM": "1949516888592680059852669907037867980800",
    "SCORE_DEN": "1343285009105095348743847474054775337361",
    "DECIDING_KNOT_M": "244112",
    "ARGMAX_COUNT": "1",
    "DECIDING_KNOT_C": "76153003460651564837994918243666718",
    "NEAR_MAX_ABS_1E-10_COUNT": "735626",
    "SCORE_LT_BOUND": "TRUE",
}
ok = True
for path in sys.argv[1:]:
    kv = dict(l.rstrip("\n").split("=", 1) for l in open(path) if "=" in l)
    for k, want in claims.items():
        got = kv.get(k)
        tag = "MATCH" if got == want else "DIFFERS"
        ok &= got == want
        print(f"{tag:8s} {path.split('/')[-1]:20s} {k:26s} claimed={want} computed={got}")
print("CLAIMS:", "ALL MATCH" if ok else "DISCREPANCY")
sys.exit(0 if ok else 1)
EOF
cat logs/claims_check.txt

step "7. off-knot bridge + red-team controls (both verifiers)"
T_BR=$( { time "$PY" -I verify_bridge_and_controls.py --cert "$CERT" --sha "$SHA_EXPECT" \
          --kron-out logs/kronecker_main.txt --c-out logs/c_ntt_main.txt --cvec logs/cvec_kron.txt \
          --py "$PY" --cbin bin/verify_c_ntt --workdir controls --logdir logs/controls \
          > logs/bridge_controls.txt; } 2>&1 ) || true
cat logs/bridge_controls.txt; echo "wall_seconds=$T_BR" | tee logs/bridge_wall.txt

step "8. SHA256SUMS"
shasum -a 256 verify_kronecker.py verify_c_ntt.c verify_bridge_and_controls.py replay.sh \
  "$CERT" logs/kronecker_main.txt logs/c_ntt_main.txt logs/agreement.txt logs/claims_check.txt \
  logs/bridge_controls.txt logs/controls/controls_table.md > SHA256SUMS
cat SHA256SUMS

step "VERDICT"
V1="$(grep '^VERDICT=' logs/kronecker_main.txt | cut -d= -f2)"
V2="$(grep '^VERDICT=' logs/c_ntt_main.txt | cut -d= -f2)"
BR="$(grep '^BRIDGE_AND_CONTROLS=' logs/bridge_controls.txt | cut -d= -f2)"
echo "python=$V1 c=$V2 agreement=$AGREE claims_rc=$CLAIMS_RC bridge_controls=$BR"
if [[ "$V1" == ACCEPT && "$V2" == ACCEPT && $AGREE == 1 && $CLAIMS_RC == 0 && "$BR" == PASS ]]; then
  echo "REPLAY VERDICT: HOLDS" | tee logs/verdict.txt
else
  echo "REPLAY VERDICT: DISCREPANCY" | tee logs/verdict.txt; exit 1
fi
