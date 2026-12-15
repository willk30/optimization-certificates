import SpikeErdos36
open MeasureTheory Set
namespace Replay1b

def admissible (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ t, 0 ≤ f t ∧ f t ≤ 1) ∧
  (∀ t, t ∉ Icc (-1 : ℝ) 1 → f t = 0) ∧ (∫ t in Icc (-1 : ℝ) 1, f t = 1)

noncomputable def score (f : ℝ → ℝ) (s : ℝ) :=
  ∫ t in Icc (-1 : ℝ) 1, f t * (if t+s ∈ Icc (-1 : ℝ) 1 then 1 - f (t+s) else 0)

noncomputable def constant1b : ℝ :=
  sInf ((fun f => sSup (score f '' Icc (-2 : ℝ) 2)) '' {f | admissible f})

theorem recover :
    (∃ f, admissible f ∧ ∀ s : ℝ, score f s ≤
      (13224609047320360530555638926897635 : ℝ) / 34723485241451659765797694201659392) ∧
    constant1b ≤ (13224609047320360530555638926897635 : ℝ) / 34723485241451659765797694201659392 ∧
    constant1b < (380854886983904869 : ℝ) / 1000000000000000000 :=
  ⟨SpikeErdos36.erdos_36_upper_spike_all, SpikeErdos36.C1b_le_spikeBound,
    SpikeErdos36.C1b_lt_spikeBoundDecimal⟩

#print axioms recover
#print axioms SpikeErdos36.erdos_36_upper_spike_all
#print axioms SpikeErdos36.C1b_le_spikeBound
#print axioms SpikeErdos36.C1b_lt_spikeBoundDecimal
end Replay1b
