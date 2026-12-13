import YangMillsUniqueness.Spatial.HilbertArrayLp

/-! Integrable coercive energies from genuine pointwise comparisons.
Both integrability and the two integral inequalities are conclusions. -/

namespace YangMillsUniqueness.Geometry.WeightedQuadraticEnergy
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem weighted_bounds {T I m M j Q N : ℝ} (hT : 0 < T) (hm : 0 < m) (hM : 0 < M)
    (hQ : 0 ≤ Q) (hmj : m ≤ j) (hjM : j ≤ M) (hlo : N ≤ T * Q) (hhi : Q ≤ I * N) :
    (m / T) * N ≤ j * Q ∧ j * Q ≤ (M * I) * N := by
  constructor
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hT).mpr
    calc
      m * N ≤ m * (T * Q) := mul_le_mul_of_nonneg_left hlo hm.le
      _ = T * (m * Q) := by ring
      _ ≤ T * (j * Q) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmj hQ) hT.le
      _ = _ := mul_comm _ _
  · calc
      j * Q ≤ M * Q := mul_le_mul_of_nonneg_right hjM hQ
      _ ≤ M * (I * N) := mul_le_mul_of_nonneg_left hhi hM.le
      _ = _ := by ring

variable {X V : Type*} [MeasurableSpace X] (μ : Measure X)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem integral_bounds (q : Lp V 2 μ) (e : X → ℝ) (he : AEStronglyMeasurable e μ)
    {L C : ℝ} (hL : 0 ≤ L) (hb : ∀ᵐ x ∂μ, L * ‖q x‖ ^ 2 ≤ e x ∧ e x ≤ C * ‖q x‖ ^ 2) :
    Integrable e μ ∧ L * ‖q‖ ^ 2 ≤ ∫ x, e x ∂μ ∧ (∫ x, e x ∂μ) ≤ C * ‖q‖ ^ 2 := by
  have hi : Integrable e μ := ((Lp.memLp q).integrable_norm_pow (by norm_num)).const_mul C |>.mono' he (by
    filter_upwards [hb] with x hx
    have hn : 0 ≤ e x := (mul_nonneg hL (sq_nonneg _)).trans hx.1
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hx.2)
  refine ⟨hi, ?_, ?_⟩
  · have h := integral_mono_ae (((Lp.memLp q).integrable_norm_pow (by norm_num)).const_mul L) hi (hb.mono fun _ hx => hx.1)
    simpa only [integral_const_mul, ← Spatial.HilbertArrayLp.norm_sq_eq_integral] using h
  · have h := integral_mono_ae hi (((Lp.memLp q).integrable_norm_pow (by norm_num)).const_mul C) (hb.mono fun _ hx => hx.2)
    simpa only [integral_const_mul, ← Spatial.HilbertArrayLp.norm_sq_eq_integral] using h

end
end YangMillsUniqueness.Geometry.WeightedQuadraticEnergy
