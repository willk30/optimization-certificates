#!/usr/bin/env bash
# End-to-end clean-room verification script for C_91 <= 2995553/10000000 = 0.2995553.
# Optional env vars:
#   SKIP_REGEN=1          Skip regenerating w=6 (full) and w=7 (strict_lex) (~32s on 28 cores).
#   CERT_W9=/path/to.bin  Also SHA-256 check, verify_u64 --negative-controls, and raw_audit_u64 on w=9.
set -euo pipefail

export PYTHONDONTWRITEBYTECODE=1

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
RES_DIR="${ROOT_DIR}/results"
cd "${ROOT_DIR}"

PYTHON_BIN="${PYTHON:-python3}"
CC_BIN="${CC:-clang}"
THREADS="${THREADS:-28}"
if command -v nproc >/dev/null 2>&1; then
    NCORES="$(nproc)"
elif command -v sysctl >/dev/null 2>&1; then
    NCORES="$(sysctl -n hw.ncpu)"
else
    NCORES=4
fi
if [ "${THREADS}" -gt "${NCORES}" ]; then
    THREADS="${NCORES}"
fi

WORK_DIR="$(mktemp -d "${ROOT_DIR}/.replay.XXXXXX")"
trap 'rm -rf -- "${WORK_DIR}"' EXIT

echo "=== [1/6] Compiling C99/C11 solvers, independent verifiers, and raw DP audits (-O3 -Wall -Wextra -Werror) ==="
${CC_BIN} -O3 -Wall -Wextra -Werror -pthread src/lfrontier_c91.c -lm -o "${WORK_DIR}/lfrontier_c91"
${CC_BIN} -O3 -Wall -Wextra -Werror -pthread src/lfrontier_u64.c -lm -o "${WORK_DIR}/lfrontier_u64"
${CC_BIN} -O3 -Wall -Wextra -Werror -pthread verify/verify_cert.c -o "${WORK_DIR}/verify_cert"
${CC_BIN} -O3 -Wall -Wextra -Werror -pthread verify/verify_u64.c -o "${WORK_DIR}/verify_u64"
${CC_BIN} -O3 -Wall -Wextra -Werror verify/raw_audit_fast.c -lm -o "${WORK_DIR}/raw_audit_fast"
${CC_BIN} -O3 -Wall -Wextra -Werror verify/raw_audit_u64.c -lm -o "${WORK_DIR}/raw_audit_u64"

echo "=== [2/6] Verifying SHA-256 checksums of committed certificates ==="
if command -v shasum >/dev/null 2>&1; then
    (cd "${RES_DIR}" && shasum -a 256 -c SHA256SUMS)
else
    (cd "${RES_DIR}" && sha256sum -c SHA256SUMS)
fi

echo "=== [3/6] Independent exact __int128 checks, negative controls, and raw O(n^2) DP audits (w=2..5) ==="
for cert in cert_w2.bin cert_w3.bin cert_w4.bin cert_w5_c99.bin; do
    "${WORK_DIR}/verify_cert" "${RES_DIR}/${cert}" -t "${THREADS}" --negative-controls
done
for cert in cert_w2.bin cert_w3.bin cert_w4.bin; do
    "${PYTHON_BIN}" verify/verify_raw_audit.py "${RES_DIR}/${cert}" --pairs 100 --pair-steps 150 --streams 5 --stream-steps 50000
done
"${WORK_DIR}/raw_audit_fast" "${RES_DIR}/cert_w5_c99.bin"

echo "=== [4/6] Lean 4.36.0 standalone export check and kernel verification ==="
"${PYTHON_BIN}" verify/export_w2_lean.py "${RES_DIR}/cert_w2.bin" "${WORK_DIR}/CertW2Data.lean"
cmp -s "${WORK_DIR}/CertW2Data.lean" "${ROOT_DIR}/lean/C91/CertW2Data.lean"
echo "export_w2_lean.py matches lean/C91/CertW2Data.lean byte-for-byte."

if command -v grep >/dev/null 2>&1; then
    BAD_AX="$(cd "${ROOT_DIR}/lean" && grep -rnE "sorry|axiom|native_decide" C91/ C91.lean | grep -vE "^C91/Audit\.lean:[0-9]+:#print axioms " || true)"
    if [ -n "${BAD_AX}" ]; then
        echo "Forbidden token found in Lean files:" >&2
        echo "${BAD_AX}" >&2
        exit 1
    fi
fi

if command -v lake >/dev/null 2>&1; then
    (cd "${ROOT_DIR}/lean" && lake build C91.CertW2 C91.Audit && lake build C91)
else
    echo "NOTE: 'lake' not found on PATH; skipping Lean rebuild (set PATH to Lean 4.36.0 to build lean/)."
fi

echo "=== [5/6] Solver regeneration checks (w=6 full and w=7 strict_lex compact-VI) ==="
if [ "${SKIP_REGEN:-0}" != "1" ]; then
    "${WORK_DIR}/lfrontier_c91" -w 6 -S 100000000 -t "${THREADS}" -i 500 -M 12000000 -o "${WORK_DIR}/cert_w6_regen.bin" -q
    "${WORK_DIR}/verify_cert" "${WORK_DIR}/cert_w6_regen.bin" -t "${THREADS}" --negative-controls
    "${WORK_DIR}/raw_audit_fast" "${WORK_DIR}/cert_w6_regen.bin"

    "${WORK_DIR}/lfrontier_u64" -w 7 -m strict_lex --f32 --compact-vi -S 100000000 -t "${THREADS}" -i 400 -E 22000000 -M 30000000 -o "${WORK_DIR}/cert_w7_slex_regen.bin" -q
    "${WORK_DIR}/verify_u64" "${WORK_DIR}/cert_w7_slex_regen.bin" -t "${THREADS}" --negative-controls
    "${WORK_DIR}/raw_audit_u64" "${WORK_DIR}/cert_w7_slex_regen.bin"
else
    echo "Skipped regeneration (SKIP_REGEN=1)."
fi

echo "=== [6/6] Optional w=9 large certificate verification ==="
if [ -n "${CERT_W9:-}" ]; then
    EXP_SHA="$(grep "cert_u64_w9_slex.bin" "${RES_DIR}/SHA256SUMS.large" | awk '{print $1}')"
    if command -v shasum >/dev/null 2>&1; then
        GOT_SHA="$(shasum -a 256 "${CERT_W9}" | awk '{print $1}')"
    else
        GOT_SHA="$(sha256sum "${CERT_W9}" | awk '{print $1}')"
    fi
    if [ "${GOT_SHA}" != "${EXP_SHA}" ]; then
        echo "SHA-256 mismatch for CERT_W9=${CERT_W9}: expected ${EXP_SHA}, got ${GOT_SHA}" >&2
        exit 1
    fi
    echo "CERT_W9 SHA-256 OK: ${GOT_SHA}"
    "${WORK_DIR}/verify_u64" "${CERT_W9}" -t "${THREADS}" --negative-controls
    "${WORK_DIR}/raw_audit_u64" "${CERT_W9}"
else
    echo "CERT_W9 not set; skipping 27.2 GiB w=9 cert check (expected SHA-256: 5f80ab12b9d269306d04fd70780500d3baf414ff2d204eb17614ae729fe213d9)."
fi

echo "=== ALL C91 REPLAY CHECKS PASSED ==="
