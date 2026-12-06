# C91 upper bound: C_91 <= 0.2995553

Certified upper bound for the average edit distance constant between two random binary strings:

```
C_91 <= 2,995,553 / 10,000,000 = 0.2995553
```

improving the previous best upper bound `0.315514` ([R2024], Lueker's technique at `h = 17` with `8.59e9` states) by `0.0159587`.

Full proof and binary format specifications are in [PROOF.md](PROOF.md). The proof uses a **Floating L-Frontier Bellman Markov Decision Process (MDP)** quotiented by Klein-4 symmetry (`X <-> Y` swap and `0 <-> 1` bit complement). At window width `w = 9` under the deterministic `strict_lex` policy, the closed state space has `2,431,650,977` canonical 54-bit trit-diff states packed into `uint64_t` keys. At scale `S = 10,000,000`, the integer potential `v` spans `[0, 80,147,771]` and satisfies every Bellman edge inequality with `gap = 2,995,553` in exact `__int128` arithmetic. Already at `w = 4` (`25,529` closed states, `0.02s`), the method certifies `3,922,073 / 12,500,000 = 0.31376584 < 0.315514`.

## Verification Scope

- **Zero-Mathlib Lean 4.36.0 (`lean/`):** Formally proves the transition validity invariant (`C91.valid_stepDir`), anti-diagonal lower bound (`C91.runPairsCost_ge_minAntiDiag`), Klein-4 quotient lifting (`C91.bellman_lift_from_quotient`), pair-to-transcript identity (`C91.sumPairs_eq_pow_sumTranscript`), finite-length Bellman telescoping (`C91.c91_master_finite`), and the kernel-checked `w = 2` certificate (`C91.c91_w2_unconditional`, `by decide`, standard axioms only).
- **Prose asymptotic bridge (Theorem 4 in `PROOF.md`):** Connects the anti-diagonal minimum `V_{2n}` from `C91.c91_master_finite` to `C_91` via subadditivity, swap symmetry, and McDiarmid's inequality.
- **Independent zero-float C checkers (`verify/`):** `verify_cert.c` (`C91FRT01` format) and `verify_u64.c` (`C91U6401` format) share zero code with the solvers, check every state in exact `__int128` arithmetic, and include 6 negative controls (`NC1`-`NC6`).
- **Independent raw `O(n^2)` DP & Monte Carlo audits (`verify/`):** `verify_raw_audit.py` and `raw_audit_fast.c` / `raw_audit_u64.c` verify that simulated un-quotiented trajectories never violate exact Levenshtein DP values along corners or legs.

## Certificate Ladder

| Width `w` | Policy | Format | Closed States | Scale `S` | Exact Rational UB | 9-dp UB | Status |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `2` | `full` | `C91FRT01` | `96` | `10^8` | `8506001 / 25000000` | `0.340240040` | Committed (`results/cert_w2.bin`) + Lean 4 `by decide` |
| `3` | `full` | `C91FRT01` | `1,638` | `10^8` | `1007597 / 3125000` | `0.322431040` | Committed (`results/cert_w3.bin`) |
| `4` | `full` | `C91FRT01` | `25,529` | `10^8` | `3922073 / 12500000` | `0.313765840` | Committed (`results/cert_w4.bin`, beats `0.315514`) |
| `5` | `full` | `C91FRT01` | `367,868` | `10^8` | `15430429 / 50000000` | `0.308608580` | Committed (`results/cert_w5_c99.bin`) |
| `6` | `full` | `C91FRT01` | `4,813,523` | `10^8` | `30513167 / 100000000` | `0.305131670` | Regenerated in `verify/replay.sh` (`~5.5s`) |
| `7` | `strict_lex` | `C91U6401` | `20,743,651` | `10^8` | `15152769 / 50000000` (`15152807 / 50000000` in `--f32 --compact-vi`) | `0.303055380` (`0.303056140` `--f32`) | Regenerated (`--f32 --compact-vi`) in `verify/replay.sh` (`~26s`) |
| `7` | `full` | `C91FRT01` | `61,781,507` | `10^8` | `30263021 / 100000000` | `0.302630210` | Regenerable (`1.2 GiB`) |
| `8` | `strict_lex` | `C91U6401` | `229,361,267` | `10^8` | `1204351 / 4000000` | `0.301087750` | Regenerable (`2.6 GiB`) |
| `8` | `lex1` | `C91U6401` | `415,747,195` | `10^8` | `7518933 / 25000000` | `0.300757320` | Regenerable (`5.0 GiB`) |
| `9` | `strict_lex` | `C91U6401` | `2,431,650,977` | `10^7` | `2995553 / 10000000` | `0.299555300` | Verified in `results/verify_w9_slex.log` (`27.2 GiB`) |

## Quick Clean-Room Replay (Pure Python 3 Stdlib + C99 + Optional Lean 4)

```sh
bash verify/replay.sh
```

This compiles all solvers and checkers with `-O3 -Wall -Wextra -Werror`, verifies SHA-256 checksums in `results/SHA256SUMS`, checks `w=2..5` (`--negative-controls` and raw DP audits), checks byte-exact regeneration of `lean/C91/CertW2Data.lean`, builds the zero-Mathlib Lean 4 project (`lake build C91` if `lake` is installed), and regenerates + verifies `w=6` and `w=7 strict_lex` from scratch (~1-2 minutes total). Set `SKIP_REGEN=1` to skip `w=6`/`w=7` solver regeneration (~5 seconds).

## Large `w=9` Certificate (`cert_u64_w9_slex.bin`)

The `w = 9` binary certificate (`29,179,811,772` bytes, `27.2 GiB`, SHA-256 `5f80ab12b9d269306d04fd70780500d3baf414ff2d204eb17614ae729fe213d9`) is omitted from git due to size and can be regenerated deterministically (~40.6 GB peak RAM, ~91 min on 28 Apple Silicon threads) via:

```sh
clang -O3 -Wall -Wextra -Werror -pthread src/lfrontier_u64.c -lm -o lfrontier_u64
./lfrontier_u64 -w 9 -m strict_lex --f32 --compact-vi --vi-tol 1e-5 \
  --ckpt ckpt_w9_slex.bin -S 10000000 -t 28 -i 500 -E 2450000000 -M 2750000000 \
  -o cert_u64_w9_slex.bin
```

To verify an existing `cert_u64_w9_slex.bin` directly (`< 30 GB` RAM, `~38s` for `verify_u64` and `~10m` including `raw_audit_u64`):

```sh
CERT_W9=/path/to/cert_u64_w9_slex.bin SKIP_REGEN=1 bash verify/replay.sh
```

SHA-256 digests for all un-committed medium and large certificates are recorded in [results/SHA256SUMS.large](results/SHA256SUMS.large). The verbatim `w = 9` verification and `20M`-step audit output is in [results/verify_w9_slex.log](results/verify_w9_slex.log).

## Contents

| Path | Description |
| --- | --- |
| `PROOF.md` | Full proof of Theorems 1-4 and binary formats `C91FRT01` / `C91U6401` |
| `src/lfrontier_c91.c` | Untrusted `C91FRT01` solver (`w <= 9`, arbitrary `full`/`lex` policies) |
| `src/lfrontier_u64.c` | Untrusted 256-shard `C91U6401` solver with prefix buckets and `--compact-vi` |
| `verify/verify_cert.c` | Independent zero-float `__int128` verifier + 6 negative controls (`C91FRT01`) |
| `verify/verify_u64.c` | Independent zero-float `__int128` verifier + 6 negative controls (`C91U6401`) |
| `verify/raw_audit_fast.c` | C raw bitstring $O(n^2)$ Levenshtein DP audit + 20M-step Monte Carlo (`C91FRT01`) |
| `verify/raw_audit_u64.c` | C raw bitstring $O(n^2)$ Levenshtein DP audit + 20M-step Monte Carlo (`C91U6401`) |
| `verify/verify_raw_audit.py` | Pure-stdlib Python raw bitstring $O(n^2)$ DP audit (`C91FRT01`) |
| `verify/export_w2_lean.py` | Pure-stdlib exporter from `results/cert_w2.bin` to `lean/C91/CertW2Data.lean` |
| `verify/replay.sh` | Clean-room end-to-end replay script |
| `lean/` | Standalone zero-Mathlib Lean 4.36.0 project (`C91.{EditDist,Automaton,Symmetry,Bellman,CertW2,Audit}`) |
| `results/` | Committed `w=2..5` certs, `SHA256SUMS`, `SHA256SUMS.large`, `verify_w9_slex.log`, `summary.json` |
