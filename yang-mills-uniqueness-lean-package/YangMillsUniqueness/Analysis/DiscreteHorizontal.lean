import YangMillsUniqueness.Analysis.DiscreteVelocityLimit
import YangMillsUniqueness.Analysis.ContinuousTimeLpTest
import YangMillsUniqueness.Geometry.MatrixRotationLp

/-!
# Exact stationarity along the actual affine interpolants

Skewness cancels the extra affine displacement. Thus stationarity at the
left node gives exact orthogonality of the step velocity against the
affine path itself. The path need not be group-valued. Actual constant
minimization and the proved exponential variation supply node stationarity.
-/

namespace YangMillsUniqueness.DiscreteHorizontal

noncomputable section
open Set MeasureTheory Filter Geometry
open scoped Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem segment_orthogonal (J : H →L[ℝ] H) (hJ : ∀ v, inner ℝ v (J v) = 0)
    {a b t : ℝ} {x y : H} (hs : inner ℝ (y-x) (J x) = 0) :
    inner ℝ ((b-a)⁻¹ • (y-x)) (J (DiscreteGaugeEnergy.segment a b x y t)) = 0 := by
  simp only [DiscreteGaugeEnergy.segment, map_add, map_smul, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hs, hJ, mul_zero, add_zero]

theorem stepVelocity_orthogonal (J : H →L[ℝ] H) (hJ : ∀ v, inner ℝ v (J v) = 0)
    (time : ℕ → ℝ) (S : ℕ → H) (n : ℕ) (htime : StrictMono time)
    (hnode : ∀ j < n, inner ℝ (S (j+1)-S j) (J (S j)) = 0) (t : ℝ) :
    inner ℝ (DiscreteInterpolation.stepVelocity time S n t)
      (J (DiscreteInterpolation.path time S n t)) = 0 := by
  rw [DiscreteInterpolation.stepVelocity, sum_inner]
  apply Finset.sum_eq_zero
  intro j hj
  by_cases ht : t ∈ Ioc (time j) (time (j+1))
  · rw [indicator_of_mem ht]
    rw [DiscreteInterpolation.path_eq_segment time S n htime (Finset.mem_range.mp hj) ⟨ht.1.le, ht.2⟩]
    exact segment_orthogonal J hJ (hnode j (Finset.mem_range.mp hj))
  · rw [indicator_of_notMem ht, inner_zero_left]

theorem velocityLp_orthogonal (J : H →L[ℝ] H) (hJ : ∀ v, inner ℝ v (J v) = 0)
    {T : ℝ} (hT : 0 ≤ T) (time : ℕ → ℝ) (S : ℕ → H) (n : ℕ) (htime : StrictMono time)
    (hnode : ∀ j < n, inner ℝ (S (j+1)-S j) (J (S j)) = 0) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      inner ℝ (DiscreteVelocityLimit.velocityLp time S n t)
        (J (ContinuousTimeLpTest.clamped hT
          ⟨fun t : Icc (0 : ℝ) T => DiscreteInterpolation.path time S n t,
            (DiscreteInterpolation.continuous_path time S n).comp continuous_subtype_val⟩ t)) = 0 := by
  filter_upwards [ae_restrict_of_ae (DiscreteVelocityLimit.velocityLp_ae time S n),
    ae_restrict_mem measurableSet_Icc] with t ht htI
  rw [ht]
  dsimp only [ContinuousTimeLpTest.clamped]
  rw [projIcc_of_mem hT htI]
  exact stepVelocity_orthogonal J hJ time S n htime hnode t

end
end YangMillsUniqueness.DiscreteHorizontal
