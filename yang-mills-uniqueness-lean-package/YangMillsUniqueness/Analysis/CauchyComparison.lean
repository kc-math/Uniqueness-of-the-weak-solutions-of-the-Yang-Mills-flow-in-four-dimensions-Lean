import Mathlib.Topology.MetricSpace.Cauchy

/-!
# A quantitative comparison transports actual Cauchy sequences

This elementary metric lemma applies the proved curvature difference
estimates to the value, full derivative and critical Sobolev norms.
-/

namespace YangMillsUniqueness.CauchyComparison

open Filter
variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

theorem of_dist_le_mul {u : ℕ → E} {v : ℕ → F} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ m n, dist (u m) (u n) ≤ K*dist (v m) (v n))
    (hv : CauchySeq v) : CauchySeq u := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hp : 0 < K+1 := by linarith
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hv (ε/(K+1)) (div_pos hε hp)
  refine ⟨N, ?_⟩
  intro m hm n hn
  calc
    dist (u m) (u n) ≤ K*dist (v m) (v n) := h m n
    _ ≤ (K+1)*dist (v m) (v n) := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < ε := by
      have hh := (mul_lt_mul_of_pos_left (hN m hm n hn) hp)
      simpa only [mul_div_cancel₀ _ (ne_of_gt hp)] using hh

end YangMillsUniqueness.CauchyComparison
