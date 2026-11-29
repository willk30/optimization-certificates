# Clean-room replay of PR #411: `[VH2026]` C_{1d} ≤ 1.451305475292589

**Verdict: HOLDS.** Every quantitative claim in PR #411 matches my computation exactly. The certificate proves C_{1d} ≤ 1451305475292589/10^15, with a margin of about 6.5 × 10⁻¹⁷.

- Replayed: 2026-11-28 on a Mac Studio (Darwin 27.2.0, 30 cores). Single command: `FRESH=1 bash replay.sh`, exit 0.
- Run log: `logs/replay_run.txt`. Final line: `REPLAY VERDICT: HOLDS`.
- Scope: read-only. Nothing was pushed, no PR was opened, no comment was posted. `opt_pr_repo` and `publish_certs` were not touched.

## 1. Clean-room protocol

| Item | What was done |
|---|---|
| Data fetched | Only `c1d_upper_n819200.json.gz`, from the pinned GitHub raw URL (commit `8762e317…`) into `data/` |
| SHA-256 | `d6cad1be8a0d898be77a51ea0e27267770ab8f34f7db8f88702349dbaf4dd7a4`, matches the PR |
| Zenodo `10.5281/zenodo.24573271` | Downloaded only the same data file into `zenodo_copy/`. `cmp` says it is **byte-identical** to the GitHub copy. Its MD5 `2c439d645c4cfc990769dbc9c9a79c99` matches the MD5 that the Zenodo record API lists |
| Author code | **Not downloaded, read, or run.** The Zenodo record also lists `verify_c1d_*.py`, `gpu_c1d_deep.py`, `main.tex` and a PDF; none were fetched. Only the record's JSON file listing (names, sizes, MD5s) was read |
| Untrusted data handling | The data lives in its own directories. Scripts get paths as arguments, and Python always runs as `python3 -I` |

## 2. Mathematics used (derived from the definition alone)

Let f = Σ_{i=0}^{N-1} v_i · 1[−1/4 + ih, −1/4 + (i+1)h) with h = 1/(2N).

- Each cell pair (i, j) adds v_i v_j times a triangle of height h, centred at −1/2 + (i+j+1)h.
- So f∗f is piecewise linear, with knots at −1/2 + kh. Its value at knot k = m+1 is h·c_m, where c_m = Σ_{i+j=m} v_i v_j. It is 0 at ±1/2.
- |·| of a linear function is convex on each piece, so the supremum is attained at a knot: sup|f∗f| = h · max_m |c_m|.
- ∫f = hS, so **C(f) = 2N · max_m |c_m| / S²**, an exact rational.

`verify_bridge_and_controls.py` re-checks each step directly from the overlap-integral definition (§5).

## 3. The two independent exact verifiers (no shared code)

| | `verify_kronecker.py` | `verify_c_ntt.c` |
|---|---|---|
| Language and dependencies | CPython 3.9.6 stdlib only, `python3 -I` | C99 + `unsigned __int128`, zlib, GMP 6.3.0; `cc -O3` (Apple clang 21) |
| Autoconvolution method | Carry-free Kronecker substitution. Heights are shifted to w = v + B ≥ 0 (B = max\|v\|), packed into 136-bit slots, squared once as a 111-Mbit integer, and corrected exactly: V² = W² − 2B·VU − B²U² | Four NTTs modulo 62-bit primes k·2²³+1 (found and Miller–Rabin certified at start-up: 4611686018326724609, …309947393, …058289153, …017974403073), length 2²¹, then Garner mixed-radix CRT into signed GMP integers. Checks that the CRT modulus exceeds 2N·max\|v\|² and that wrap-around coefficients are zero |
| Cross-checks | Σc_m = S²; polynomial identity C(x) ≡ V(x)² mod 2⁶¹−1 at 6 points; direct O(N) sum of the deciding knot | Σc_m = S²; direct O(N) `__int128`→GMP sum of the deciding knot |
| Own parsers | `gzip` + `json`; rejects duplicate keys, NaN/Infinity, and any non-`int` entry (bool, float, string, null) | Hand-written JSON tokenizer, its own SHA-256, and zlib with CRC check; rejects frac/exp tokens, strings, bools, nulls, duplicate keys and trailing data |
| Wall time | **75.6 s** (the 111-Mbit squaring takes 71 s) | **2.3 s** (NTT 1.6 s) |

**Bit-for-bit agreement:** all 27 shared output keys are identical (`logs/agreement.txt`). That includes the SHA-256 of the entire autoconvolution vector: 1,638,399 exact c_m, one decimal per line, hash `ed34fa6b0095f4f37468a4f13995274173b13cb05881bf849017704aacb506ec`.

## 4. Results compared with PR #411

| Quantity | PR #411 claim | Python (Kronecker) | C (NTT) | Status |
|---|---|---|---|---|
| N | 819200 | 819200 | 819200 | MATCH |
| max \|v_i\| | 72057594037927928 | 72057594037927928 | 72057594037927928 | MATCH |
| S = Σ v_i | 293206822196766257848 | same | same | MATCH |
| exact score num | 1949516888592680059852669907037867980800 | same | same | MATCH |
| exact score den | 1343285009105095348743847474054775337361 | same | same | MATCH |
| deciding knot m | 244112 (unique) | 244112, ARGMAX_COUNT = 1 | 244112, 1 | MATCH |
| c_m | 76153003460651564837994918243666718 | same (and the direct sum gives the same) | same | MATCH |
| knots within 10⁻¹⁰ of max | 735626 | 735626 | 735626 | MATCH (see note) |
| score < 1451305475292589/10¹⁵ | yes | TRUE | TRUE | MATCH |

No number differs, not even by 1.

Additional exact facts:

- **Score:** 1.4513054752925889347083005816865275652405… (40 digits, truncated).
- **Margin:** bound − score = 87705361047616361504793204012658117629 / 1343285009105095348743847474054775337361000000000000000 ≈ **6.529 × 10⁻¹⁷**. The 15-digit claim is a valid upper rounding. It cannot be tightened to …588 (control C03).
- **Location:** the deciding knot is at t* = −575087/1638400. The fraction is in lowest terms and already reduced by the GCD.
- **Signed extremes:**
  - max c_m = +76153003460651564837994918243666718 (the deciding knot).
  - min c_m = −76153003460592817104971454841939651, only 7.7 × 10⁻¹³ (relative) smaller in magnitude.
  - So the value is the same whether the problem is read as sup |f∗f| or sup f∗f.
- **Note on "735626":** it is reproduced exactly under the reading "knots m with 2N·|c_m|/S² ≥ score − 10⁻¹⁰", which counts both signs. The other readings give 736541 (relative tolerance M·(1 − 10⁻¹⁰)) and 728020 (same sign as c_{m*} only). Both verifiers print all three.

## 5. Off-knot and mathematical-bridge check (`verify_bridge_and_controls.py`, all PASS)

This script uses its own code. f∗f(t) is computed from ∫ f(s) f(t−s) ds by exact interval-overlap integration; the knot formula is never assumed.

**Part A** (60 random small step functions, exact `Fraction`s). For each one, the script confirms:

- knot values equal h·c_{k−1}, and the endpoint values are 0;
- off-knot values at 3 random rationals in every piece equal the linear interpolation;
- f∗f is 0 outside [−1/2, 1/2];
- ∫ f∗f = (∫f)², via Simpson's rule with directly evaluated midpoints;
- the sup over a 50N-point rational grid equals the max knot value;
- the closed form 2N·max|c|/S² holds.

The constant function gives exactly 2.

**Part B** (the real N = 819200 certificate, exact integers, 5.6 s):

- Overlap-integrated f∗f at t* equals h·c_{m*}, and the script's own direct sum gives the same c_{m*}.
- At 10 off-knot points, the exact overlap integral equals the interpolation of independently summed knot values. Six points are around t* (θ = 1/2, 1/3, 7/11, 999/1000, 1/1000 on both adjacent pieces) and four are at random pieces with random denominators up to 10⁶.
- On both pieces next to t*, |f∗f| off-knot is strictly smaller than at t*.
- |f∗f(t*)| / (∫f)² equals both verifiers' exact fraction.
- 46 c_m (including both ends, the middle and m*) were spot-checked by direct summation against the Kronecker dump. The dump's hash equals both verifiers' `C_VECTOR_SHA256`.

## 6. Red-team and negative controls (77 control certificates × 2 verifiers, all as expected, 84 s in parallel)

Full table with both verifiers' reasons: `logs/controls/controls_table.md`. Per-run logs: `logs/controls/`.

The 29 named controls (25 must reject, 4 must accept) are below. Controls C05–C29 were run **without** `--expect-sha256`, so each rejection had to come from content checks, not from the hash.

| id | Control | Expected | Py | C |
|---|---|---|---|---|
| C01 | original, correct SHA-256 | ACCEPT | ✔ | ✔ |
| C02 | corrupted expected SHA-256 | REJECT | ✔ | ✔ |
| C03 | bound tampered to 1451305475292588/10¹⁵ | REJECT (bound) | ✔ | ✔ |
| C04 | JSON `claim` tampered to 1.451305475292588 | REJECT | ✔ | ✔ |
| C05 / C06 | v[122056] += 1 / v[0] −= 1, metadata unchanged | REJECT | ✔ | ✔ |
| C07 / C08 | zero sum [3,−1,−2] / all-zero vector | REJECT | ✔ | ✔ |
| C09 / C10 / C11 | wrong length (drop one, append one, declared n = 819201) | REJECT | ✔ | ✔ |
| C12–C17 | float64 entry, `12345.0`, `"123"`, `true`, `null`, `1e3` | REJECT | ✔ | ✔ |
| C18 / C19 / C20 | gzip cut in half / trailer removed / one byte flipped (CRC) | REJECT | ✔ | ✔ |
| C21 | sign-flipped vector, stale metadata | REJECT | ✔ | ✔ |
| C22 | sign-flipped vector, consistent metadata (C(−f) = C(f), so valid) | ACCEPT | ✔ | ✔ |
| C23 | v[244112] += 10¹², metadata stripped. Independently shown to give score ≥ 1.451307115690624 | REJECT (bound) | ✔ | ✔ |
| C24 | original heights with all metadata stripped (only `n`, `v_int`) | ACCEPT | ✔ | ✔ |
| C25 / C26 | v = [1] (score exactly 2): bound 2.000000001 / bound exactly 2 (strict) | ACCEPT / REJECT | ✔ | ✔ |
| C27 | duplicate JSON key `n` | REJECT | ✔ | ✔ |
| C28 / C29 | declared `score_num` + 1 / declared `max_abs_v` − 1 | REJECT | ✔ | ✔ |

There were also **48 differential controls**: 24 random certificates with N from 1 to 24 and |v| up to 9, 10⁶, 2⁴⁰ or 2⁶¹. For each one:

- both verifiers' exact fraction equals the brute-force overlap-integral score;
- both verifiers ACCEPT when the bound is that score + 10⁻³⁰;
- both verifiers REJECT when the bound is exactly that score.

## 7. Files

| File | Purpose |
|---|---|
| `replay.sh` | Single-command end-to-end replay (`FRESH=1` forces a re-download) |
| `verify_kronecker.py` | Verifier #1, pure stdlib |
| `verify_c_ntt.c` (built to `bin/verify_c_ntt`) | Verifier #2 |
| `verify_bridge_and_controls.py` | Bridge checks and controls |
| `logs/kronecker_main.txt`, `logs/c_ntt_main.txt` | Full verifier outputs |
| `logs/agreement.txt`, `logs/claims_check.txt`, `logs/bridge_controls.txt`, `logs/verdict.txt` | Comparison, claims check, bridge/controls and verdict logs |
| `logs/cvec_kron.txt` | All 1,638,399 exact c_m (59 MB) |
| `SHA256SUMS` | Hashes of the scripts, the certificate, the main logs and this report |

## 8. Caveats

- I took the definition sup_t |f∗f(t)| / (∫f)² on [−1/4, 1/4] from the task brief. I did not re-read the teorth repository's `constants/1d` page in this replay. Because max c_m > |min c_m|, the bound is the same under the signed reading (sup f∗f).
- This replay certifies one thing: the published step function achieves this exact value. That gives an upper bound on C_{1d}, because the infimum over all f is at most the value of any admissible f. It does not check the PR's prose, its citations, or its optimizer.
