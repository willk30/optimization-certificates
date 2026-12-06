# Floating L-Frontier Upper Bound for the Random Binary Edit Distance Constant $C_{91}$

## 1. Main Result

Let $X, Y$ be independent uniformly random infinite binary bitstreams over $\{0, 1\}$, and let $\mathrm{ed}(u, v)$ denote the Levenshtein edit distance (minimum number of single-bit insertions, deletions, and substitutions turning $u$ into $v$). With $e_n := \mathbb{E}[\mathrm{ed}(X[0..n), Y[0..n))]$, subadditivity gives

$$C_{91} := \lim_{n \to \infty} \frac{e_n}{n} = \inf_{n \ge 1} \frac{e_n}{n}.$$

**Theorem (Width-9 Floating L-Frontier Upper Bound).**
$$C_{91} \le \frac{2{,}995{,}553}{10{,}000{,}000} = 0.2995553.$$

This improves the previous best upper bound $0.315514$ [R2024] by $0.0159587$, using a $2{,}431{,}650{,}977$-state Klein-4-reduced Bellman certificate at window width $w = 9$ under the deterministic `strict_lex` leg-comparison policy (`S = 10^7`, `gap = 2,995,553`). Even at width $w = 4$ ($25{,}529$ closed states, solved in $0.02\text{ s}$), the method certifies $C_{91} \le 3{,}922{,}073 / 12{,}500{,}000 = 0.31376584$.

## 2. Floating L-Frontier Automaton and Prefix State (Theorem 1)

Fix window width $w \ge 2$. At any step after revealing $i$ bits of $X$ and $j$ bits of $Y$, the automaton stores a scalar corner upper bound $B \in \mathbb{Z}$ together with a raw state $s = (R, C, xb, yb) \in \mathrm{RawState}_w$:

- $R : \{0, \dots, w\} \to \mathbb{Z} \cup \{\infty\}$ with $R[0] = 0$, encoding differential DP values along the current row segment $(i, j - k)$ for $k \in \{0, \dots, w\}$.
- $C : \{0, \dots, w\} \to \mathbb{Z} \cup \{\infty\}$ with $C[0] = 0$, encoding differential DP values along the current column segment $(i - k, j)$ for $k \in \{0, \dots, w\}$.
- $xb \in \{0, 1\}^w$ and $yb \in \{0, 1\}^w$: the newest $w$ revealed bits of $X$ and $Y$ (index $0$ holds the most recent bit).

A state $s$ is valid at $(X_{\mathrm{rev}}, Y_{\mathrm{rev}}, B)$ (`ValidState w X_rev Y_rev B s` in `lean/C91/Automaton.lean`) if:
1. $R[0] = 0$ and $C[0] = 0$;
2. `xb[k]` equals the $k$-th newest bit of $X_{\mathrm{rev}}$ whenever $k < |X_{\mathrm{rev}}|$, and similarly `yb[k]` agrees with $Y_{\mathrm{rev}}$ for $k < |Y_{\mathrm{rev}}|$;
3. Whenever $R[k] = r < \infty$, we have $k \le |Y_{\mathrm{rev}}|$ and $\mathrm{ed}(X[0..|X_{\mathrm{rev}}|), Y[0..|Y_{\mathrm{rev}}| - k)) \le B + r$;
4. Whenever $C[k] = c < \infty$, we have $k \le |X_{\mathrm{rev}}|$ and $\mathrm{ed}(X[0..|X_{\mathrm{rev}}| - k), Y[0..|Y_{\mathrm{rev}}|)) \le B + c$.

At the initial empty prefix $X_{\mathrm{rev}} = Y_{\mathrm{rev}} = []$ with $B = 0$, the state $s_{\mathrm{empty}}$ ($R[0] = C[0] = 0$, $R[k] = C[k] = \infty$ for $k \ge 1$, $xb = yb = 0^w$) satisfies `ValidState` unconditionally (`C91.valid_sEmpty`).

**Transition Step.** To advance $X$ by one new bit $x \in \{0, 1\}$ (`stepX s x`), define $nR : \{0, \dots, w\} \to \mathbb{Z} \cup \{\infty\}$ backwards from $k = w$ down to $k = 0$:

$$nR[w] = R[w] + 1,$$

$$nR[k] = \min\big(R[k] + 1,\; nR[k+1] + 1,\; R[k+1] + \mathbf{1}[x \ne yb[k]]\big) \quad (0 \le k < w),$$

where $\infty + c = \infty$. Since $R[0] = 0$, $nR[0] \le 1$ is always finite. Set step cost $d_0 := nR[0]$ and recenter:

$$B' = B + d_0, \quad R'[0] = 0, \quad R'[k] = nR[k] - d_0 \;\; (1 \le k \le w),$$

$$C'[0] = 0, \quad C'[1] = -d_0, \quad C'[k] = C[k - 1] - d_0 \;\; (2 \le k \le w),$$

and shift $x$ into $xb[0]$ (`xb'[0] = x`, `xb'[k] = xb[k-1]`). To advance $Y$ by bit $y$ (`stepY s y`), swap $(R, xb) \leftrightarrow (C, yb)$, apply `stepX`, and swap back.

**Theorem 1 (`C91.valid_stepDir` and `C91.runPairsCost_ge_minAntiDiag`).**
*If $s$ satisfies `ValidState`, then both `stepX s x` and `stepY s y` preserve `ValidState` with $B' = B + d_0$. Consequently, starting from $s_{\mathrm{empty}}$, for any deterministic raw policy $\pi_{\mathrm{raw}} : \mathrm{RawState}_w \to \{0, 1\}$ and any $M \ge 0$, the $M$-step run on $(X, Y) \in \{0,1\}^M \times \{0,1\}^M$ reaches some prefix pair $(i, M - i)$ with*

$$V_M(X, Y) := \min_{0 \le i \le M} \mathrm{ed}(X[0..i), Y[0..M - i)) \le \mathrm{ed}(X[0..i), Y[0..M-i)) \le B_M(X, Y).$$

## 3. Klein-4 Symmetry Quotient (Theorem 2)

The automaton admits an exact Klein-4 ($V_4 = \mathbb{Z}_2 \times \mathbb{Z}_2$) action on $\mathrm{RawState}_w$:

1. **Complement ($\mathrm{flip}$):** flips all bits of $xb$ and $yb$ while leaving $R, C$ unchanged. One checks bit-by-bit (`stepDir_flipRaw`) that $\mathrm{stepDir}(d, \mathrm{flip}(s), b)$ returns the exact same cost $d_0$ and complemented child state $\mathrm{flip}(s')$ as $\mathrm{stepDir}(d, s, \neg b)$. Since $b \in \{0, 1\}$ is summed uniformly over $\{0, 1\}$ and $\mathrm{key}(\mathrm{flip}(s')) = \mathrm{key}(s')$, complementing leaves expected step cost and the quotient-key child distribution invariant.
2. **Swap ($\mathrm{swap}$):** exchanges $(R, xb) \leftrightarrow (C, yb)$ (`stepDir_swapRaw`), which exchanges X-steps (`dir = false`) with Y-steps (`dir = true`) at equal cost and $\mathrm{swap}(s')$.

Every state therefore belongs to an orbit of size at most $4$. Each solver encodes a canonical side key $(R, xb)$ or $(C, yb)$ into an integer and selects the lexicographically minimum `(r0, c0), (r1, c1), (c0, r0), (c1, r1)` candidate together with flags `(sw, fl)`.

**Theorem 2 (`C91.bellman_lift_from_quotient`).**
*Let $K$ be a quotient key space equipped with invariant $\mathrm{key} : \mathrm{RawState}_w \to K$ satisfying $\mathrm{key}(\mathrm{applySym}(\mathrm{sw}, \mathrm{fl}, s)) = \mathrm{key}(s)$ and canonicalizing transform $\mathrm{canonSym} : \mathrm{RawState}_w \to \{0, 1\}^2$. Suppose $\mathrm{InCert} \subseteq K$, policy $\pi : K \to \{0, 1\}$, and potential $v : K \to \mathbb{Z}$ satisfy, for every raw state $s$ with $\mathrm{key}(s) \in \mathrm{InCert}$ and canonicalized representative $cs := \mathrm{applySym}(\mathrm{canonSym}(s).1, \mathrm{canonSym}(s).2, s)$, both canonical closure ($\mathrm{key}(r_0.2), \mathrm{key}(r_1.2) \in \mathrm{InCert}$) and the canonical Bellman inequality $S(r_0.1 + r_1.1) + v(\mathrm{key}(r_0.2)) + v(\mathrm{key}(r_1.2)) \le 2 v(\mathrm{key}(s)) + \mathrm{gap}$, where $r_b := \mathrm{stepDir}(\pi(\mathrm{key}(s)), cs, b)$. Then the lifted raw policy $\pi_{\mathrm{raw}}(s) := \pi(\mathrm{key}(s)) \oplus \mathrm{canonSym}(s).1$ and potential $v_{\mathrm{raw}}(s) := v(\mathrm{key}(s))$ keep $\mathrm{InCert}$ closed and satisfy the exact same pointwise Bellman inequality at every raw state $s$ with $\mathrm{key}(s) \in \mathrm{InCert}$.*

## 4. Pair-to-Transcript Identity and Finite Bellman Telescoping (Theorem 3)

Even though X-steps inspect bits of $X$ and Y-steps inspect bits of $Y$, at every node $s$ the choice of stream direction is fixed prior to reading the next bit. Every bit inspected along a path is fresh, independent, and uniform in $\{0, 1\}$, and each length-$M$ bitstring pair determines a unique length-$M$ transcript of consumed bits.

**Theorem 3a (`C91.sumPairs_eq_pow_sumTranscript`).**
*For every state $s$, raw policy $\pi_{\mathrm{raw}}$, and horizon $M \ge 0$,*

$$\sum_{X, Y \in \{0, 1\}^M} B_M(s, X, Y) = 2^M \sum_{\xi \in \{0, 1\}^M} \mathrm{runTranscript}(\pi_{\mathrm{raw}}, s, \xi).$$

**Theorem 3b (`C91.bellman_telescope` and `C91.c91_master_finite`).**
*Suppose $P$ is a closed subset of $\mathrm{RawState}_w$ containing $s_{\mathrm{empty}}$ on which integer potential $v(s) \in [v_{\min}, v_{\max}]$, positive integer scale $S > 0$, and integer gap $\mathrm{gap}$ satisfy at every $s \in P$:*

$$S \cdot \big(d_0(s, 0) + d_0(s, 1)\big) + v(s'_0) + v(s'_1) \le 2 v(s) + \mathrm{gap},$$

*where $s'_b = \mathrm{stepDir}(\pi_{\mathrm{raw}}(s), s, b).2$ and $d_0(s, b) = \mathrm{stepDir}(\pi_{\mathrm{raw}}(s), s, b).1$. Then for every integer $M \ge 0$,*

$$2 S \sum_{X, Y \in \{0, 1\}^M} V_M(X, Y) \le 2^{2M} \big(M \cdot \mathrm{gap} + 2(v_{\max} - v_{\min})\big),$$

*so for $(X, Y) \sim \mathrm{Uniform}(\{0, 1\}^M)^2$,*

$$\mathbb{E}[V_M(X, Y)] \le \frac{M}{2} \cdot \frac{\mathrm{gap}}{S} + \frac{v_{\max} - v_{\min}}{S}.$$

## 5. Asymptotic Bridge from Anti-Diagonal Minimum $V_{2n}$ to $C_{91}$ (Theorem 4)

The Lean 4 formalization certifies Theorems 1-3 cleanly for arbitrary $w$ and unconditionally checks `w = 2`. Here we close the final asymptotic bridge in prose: showing $\liminf_{n \to \infty} \mathbb{E}[V_{2n}] / n \ge C_{91}$, which together with Theorem 3b gives $C_{91} \le \mathrm{gap} / S$.

**Theorem 4 (McDiarmid Lower Bound for $V_{2n}$).**
*For every $n \ge 1$,*

$$\mathbb{E}[V_{2n}(X, Y)] > n C_{91} - \sqrt{2n \ln(2n + 1)} - \frac{1}{2}.$$

*Consequently, any finite Bellman certificate $(S, \mathrm{gap})$ satisfies $C_{91} \le \mathrm{gap} / S$.*

*Proof.* Set $e_{i, j} := \mathbb{E}[\mathrm{ed}(U, V)]$ for independent $U \sim \mathrm{Uniform}(\{0, 1\}^i)$ and $V \sim \mathrm{Uniform}(\{0, 1\}^j)$. Fix any $i \in \{0, \dots, 2n\}$. Split independent $X, Y \sim \mathrm{Uniform}(\{0, 1\}^{2n})$ as $X = u_1 u_2$ with $|u_1| = i, |u_2| = 2n - i$ and $Y = v_1 v_2$ with $|v_1| = 2n - i, |v_2| = i$. Aligning $u_1$ to $v_1$ and $u_2$ to $v_2$ yields a valid edit script from $X$ to $Y$, so pointwise $\mathrm{ed}(X, Y) \le \mathrm{ed}(u_1, v_1) + \mathrm{ed}(u_2, v_2)$. Taking expectations and using swap symmetry ($e_{2n-i, i} = e_{i, 2n-i}$) and subadditivity ($e_{2n} \ge 2n C_{91}$) gives

$$\mu_i := e_{i, 2n-i} = \frac{e_{i, 2n-i} + e_{2n-i, i}}{2} \ge \frac{e_{2n}}{2} \ge n C_{91}.$$

Now each $f_i(X, Y) := \mathrm{ed}(X[0..i), Y[0..2n-i))$ is a function of $2n$ mutually independent uniform bits (the first $i$ bits of $X$ and the first $2n-i$ bits of $Y$), and changing any single bit changes edit distance by at most $1$. By McDiarmid's bounded-differences inequality with $2n$ coordinate bounds of $1$, for every $t > 0$,

$$\mathbb{P}(f_i < \mu_i - t) \le \exp\!\left(-\frac{2 t^2}{2n}\right) = e^{-t^2 / n}.$$

Since $\mu_i \ge n C_{91}$ for every $0 \le i \le 2n$, a union bound over the $2n + 1$ indices yields

$$\mathbb{P}(V_{2n} < n C_{91} - t) \le \sum_{i=0}^{2n} \mathbb{P}(f_i < \mu_i - t) \le (2n + 1) e^{-t^2 / n}.$$

Because $V_{2n} \ge 0$ and $C_{91} \le 1/2 < 1$, we deterministically have $n C_{91} - V_{2n} \le n C_{91} \le n$, hence

$$n C_{91} - V_{2n} \le t + n \cdot \mathbf{1}\{V_{2n} < n C_{91} - t\}.$$

Choosing $t = \sqrt{2n \ln(2n + 1)}$ gives $(2n + 1) e^{-t^2 / n} = \frac{1}{2n + 1}$, and taking expectations proves

$$\mathbb{E}[V_{2n}] \ge n C_{91} - \sqrt{2n \ln(2n + 1)} - \frac{n}{2n + 1} > n C_{91} - \sqrt{2n \ln(2n + 1)} - \frac{1}{2}.$$

Combining this inequality with Theorem 3b at $M = 2n$,

$$n C_{91} < n \cdot \frac{\mathrm{gap}}{S} + \frac{v_{\max} - v_{\min}}{S} + \sqrt{2n \ln(2n + 1)} + \frac{1}{2},$$

dividing both sides by $n$, and sending $n \to \infty$ gives $C_{91} \le \mathrm{gap} / S$. $\square$

## 6. Binary Certificate Formats & Independent Verification

### Format 1: `C91FRT01` (`lfrontier_c91.c` / `verify/verify_cert.c`, `w <= 9`)
- Header (40 bytes, little-endian `<QiiiIqq`): `magic = 0x4339314652543031`, `w`, `Cmax`, `K_bal`, `N_closed`, `S`, `gap`.
- Payload:
  - `keys[N_closed]` (`uint64_t lo, uint64_t hi`): canonical 128-bit keys storing $w$ 6-bit offset values (`val + 20`, `63` for $\infty$) plus $w$ history bits per side.
  - `pi[N_closed]` (`uint8_t`): action (`0` = advance $X$, `1` = advance $Y$).
  - `v[N_closed]` (`int32_t`): non-negative integer Bellman potentials.

### Format 2: `C91U6401` (`lfrontier_u64.c` / `verify/verify_u64.c`, `w <= 10`)
- Because adjacent leg entries satisfy $R[k] - R[k-1] \in \{-1, 0, 1\}$ prior to $\infty$ (`INF_VAL = 99`), each step encodes in 2 bits (`d + 1`, `3` for $\infty$) plus $1$ history bit, giving $3w$ bits per side and $6w$ bits total ($54 \le 64$ bits for $w = 9$).
- Header (48 bytes, little-endian `<QiiQqqQ`): `magic = 0x4339315536343031`, `w`, `mode` (`0=full`, `1=lex1`, `2=lex2`, `3=strict_lex`), `N_closed`, `S`, `gap`, `flags` (`bit 0 = has_pi`).
- Under `strict_lex` (`mode = 3`, `flags = 0`), policy bytes are omitted; the policy selects direction from canonical $(R, C)$ by scanning $k = w$ down to $1$ and stepping `0` (`X`) if $R[k] < C[k]$, `1` (`Y`) if $C[k] < R[k]$, and `0` (`X`) on exact tie $R = C$. Note that `verify_u64.c` checks every state in `keys` unconditionally against this transition rule.
- Both C verifiers share zero source or header files with the solvers, evaluate all Bellman inequalities in exact zero-float `__int128` arithmetic, reject duplicates, non-canonical keys, trailing bytes, missing `s_empty`, and closure gaps, and include 6 automated negative controls.

### Scope of Lean 4 vs. Independent C Verification
- **Lean 4.36.0 (`lean/C91/`):** Zero-Mathlib formalization proving Theorems 1, 2, and 3 (`C91.valid_stepDir`, `C91.bellman_lift_from_quotient`, `C91.c91_master_finite`) under standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only, plus the unconditional kernel-checked (`by decide`) finite bound `C91.c91_w2_unconditional` from `cert_w2.bin` (`0.34024004`).
- **Width $w = 9$ certificate (`0.2995553*`):** Checked by the independent zero-float `__int128` C verifier `verify/verify_u64.c` (with 6/6 negative controls) and audited by `verify/raw_audit_u64.c` across $62{,}500$ exact $O(n^2)$ DP steps ($0$ corner/leg violations) plus $20 \times 10^6$-step Monte Carlo trajectories. Theorem 4 above connects $V_{2n}$ to $C_{91}$ in prose.
