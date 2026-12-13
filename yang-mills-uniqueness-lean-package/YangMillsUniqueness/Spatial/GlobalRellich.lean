import YangMillsUniqueness.Spatial.WeakTranslationEstimate
import YangMillsUniqueness.Spatial.MollifiedCompactness
import YangMillsUniqueness.Analysis.CompactApproximation

/-!
# Global L2 compactness from actual weak gradients

A common weak-gradient norm bound supplies a uniform mollification error.
The approximation is constructed from normalized smooth bumps with radii
tending to zero, with no supplied translation-continuity estimate. Fixed
mollified families are proved totally bounded by Arzela--Ascoli; finite
approximation then proves compact L2 closure of the original family.
-/

namespace YangMillsUniqueness.Spatial.GlobalRellich

noncomputable section
open MeasureTheory Geometry Set Filter Metric
open WeakCoulombAlignment LpMollification WeakTranslationEstimate
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

variable {rank : ℕ}

/-- A common bound on actual weak gradients gives a uniformly accurate
fixed mollifier for the whole family. The maximum permits empty families
without imposing an unnecessary positivity assumption on `M`. -/
theorem exists_uniform_average_approximation
    (S : Set (Lp (MatrixFiber rank) 2 (volume : Measure Domain))) (M : ℝ)
    (hgrad : ∀ q ∈ S, ∃ D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain),
      WeakGradient univ q D ∧ ‖D‖ ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ContDiffBump (0 : Domain), ∀ q ∈ S, dist q (average φ q) < ε := by
  have hlim : Tendsto (fun n => (shrinkingBump n).rOut * max M 0) atTop (𝓝 0) := by
    simpa only [zero_mul] using shrinkingBump_radius_tendsto.mul_const (max M 0)
  have hev : ∀ᶠ n : ℕ in atTop, (shrinkingBump n).rOut * max M 0 < ε :=
    (tendsto_order.mp hlim).2 ε hε
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨shrinkingBump n, ?_⟩
  intro q hq
  obtain ⟨D, hw, hD⟩ := hgrad q hq
  rw [dist_eq_norm, norm_sub_rev]
  exact (norm_average_sub_le (shrinkingBump n) q D hw).trans_lt
    ((mul_le_mul_of_nonneg_left (hD.trans (le_max_left M 0))
      (shrinkingBump n).rOut_pos.le).trans_lt hn)

/-- Global Rellich compactness for any family with common compact support,
a common L2 bound, and actual global L2 weak gradients with common bound.
No compactness, translation estimate, or Sobolev embedding is supplied. -/
theorem totallyBounded_of_support_norm_gradient_bound
    (x₀ : Domain) (R Q M : ℝ)
    (S : Set (Lp (MatrixFiber rank) 2 (volume : Measure Domain)))
    (hnorm : ∀ q ∈ S, ‖q‖ ≤ Q)
    (hsupport : ∀ q ∈ S, ∀ᵐ x ∂volume, x ∉ closedBall x₀ R → q x = 0)
    (hgrad : ∀ q ∈ S, ∃ D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain),
      WeakGradient univ q D ∧ ‖D‖ ≤ M) :
    TotallyBounded S := by
  apply CompactApproximation.totallyBounded_of_uniform_approximations
  intro ε hε
  obtain ⟨φ, hnear⟩ := exists_uniform_average_approximation S M hgrad hε
  refine ⟨average φ '' S, ?_, ?_⟩
  · exact MollifiedCompactness.totallyBounded_average_image φ x₀ R
      (le_max_right Q 0) S (fun q hq => (hnorm q hq).trans (le_max_left Q 0)) hsupport
  · intro q hq
    exact ⟨average φ q, mem_image_of_mem (average φ) hq, hnear q hq⟩

/-- Compact L2 closure of the same actual weak Sobolev family. -/
theorem isCompact_closure_of_support_norm_gradient_bound
    (x₀ : Domain) (R Q M : ℝ)
    (S : Set (Lp (MatrixFiber rank) 2 (volume : Measure Domain)))
    (hnorm : ∀ q ∈ S, ‖q‖ ≤ Q)
    (hsupport : ∀ q ∈ S, ∀ᵐ x ∂volume, x ∉ closedBall x₀ R → q x = 0)
    (hgrad : ∀ q ∈ S, ∃ D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain),
      WeakGradient univ q D ∧ ‖D‖ ≤ M) :
    IsCompact (closure S) :=
  (totallyBounded_of_support_norm_gradient_bound x₀ R Q M S hnorm hsupport hgrad).closure.isCompact_of_isClosed
      isClosed_closure

end
end YangMillsUniqueness.Spatial.GlobalRellich
