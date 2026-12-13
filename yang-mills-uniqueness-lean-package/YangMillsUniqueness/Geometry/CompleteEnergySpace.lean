import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Cauchy

/-! Positive two-sided norm-square bounds give the actual convergence
and Cauchy completeness statements for an energy on a complete space. -/

namespace YangMillsUniqueness.Geometry.CompleteEnergySpace
open Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] (E : H → ℝ) {l C : ℝ}
  (hl : 0 < l) (hb : ∀ z, l * ‖z‖ ^ 2 ≤ E z ∧ E z ≤ C * ‖z‖ ^ 2)

include hl hb in
theorem energy_nonneg (z : H) : 0 ≤ E z := (mul_nonneg hl.le (sq_nonneg _)).trans (hb z).1

include hl hb in
theorem sub_tendsto_zero {z : ℕ → H} {w : H} (hz : Tendsto z atTop (𝓝 w)) :
    Tendsto (fun n => E (z n - w)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n => C * ‖z n - w‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (tendsto_const_nhds (x := C)).mul ((hz.sub (tendsto_const_nhds (x := w))).norm.pow 2)
  exact squeeze_zero (fun n => energy_nonneg E hl hb (z n - w)) (fun n => (hb (z n - w)).2) hn

include hl hb in
theorem complete [CompleteSpace H] (z : ℕ → H)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, E (z m - z n) < ε) :
    ∃ w : H, Tendsto (fun n => E (z n - w)) atTop (𝓝 0) := by
  have hC : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hc (l * ε ^ 2) (mul_pos hl (sq_pos_of_pos hε))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖z m - z n‖ ^ 2 < ε ^ 2 := (mul_lt_mul_iff_right₀ hl).mp ((hb _).1.trans_lt (hN m hm n hn))
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hC
  exact ⟨w, sub_tendsto_zero E hl hb hw⟩

end YangMillsUniqueness.Geometry.CompleteEnergySpace
