/-
Copyright 2026 J. P. Samar. Apache-2.0.
Definitions for Erdős Problem #36 (C_{1b}) Upper Bound.
`IsValidWitness`, `complement` and `OverlapInt` below are verbatim from `Challenge.lean` of
https://github.com/jsamar/erdos36-upper-bound-lean4 at commit 57b2c92af632a1754383cea0808d40269a74fb44
(a copy is in `../reference/Challenge.lean`, SHA-256 3989155de2a4960fcd9f9832cedc406ee07cf7978212489d0912629f2dc811da).
Modified by Spike (12 Dec 2026): removed `ubExact` and `ubDecimal`, the bounds of Samar's own
N = 9,633,792 witness, which nothing here uses. See NOTICE.md in this folder.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace Erdos36UB

open MeasureTheory Set

/-- Exact continuous admissibility for Erdős #36 (`C_{1b}` on `teorth/optimizationproblems/constants/1b.html`):
    measurable `f : ℝ → ℝ`, `0 ≤ f ≤ 1`, supported on `[-1, 1]`, with `∫_{-1}^1 f = 1`. -/
def IsValidWitness (f : ℝ → ℝ) : Prop :=
  Measurable f ∧
  (∀ t : ℝ, 0 ≤ f t ∧ f t ≤ 1) ∧
  (∀ t : ℝ, t ∉ Icc (-1 : ℝ) 1 → f t = 0) ∧
  (∫ t in Icc (-1 : ℝ) 1, f t = 1)

/-- Complement `g(y) = (1 - f(y)) * 1_{[-1, 1]}(y)`. -/
noncomputable def complement (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ∈ Icc (-1 : ℝ) 1 then 1 - f y else 0

/-- Continuous overlap integral `M(f, x) = ∫_{-1}^1 f(t) g(t + x) dt`. -/
noncomputable def OverlapInt (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Icc (-1 : ℝ) 1, f t * complement f (t + x)

end Erdos36UB

end
