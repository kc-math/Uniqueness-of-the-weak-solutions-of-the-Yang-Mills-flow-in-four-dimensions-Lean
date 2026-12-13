import YangMillsUniqueness.Spatial.BallBoundedPotentialDyadic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A smooth pointwise bounded-potential estimate from ball L12 data

Nested ordinary means and the proved L2 Poincare estimate give a summable
oscillation series. This constructs point evaluation control, without
assuming a Morrey theorem or a bounded-potential embedding.
-/

namespace YangMillsUniqueness.Spatial.BallBoundedPotentialUnit
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare BallBoundedPotentialDyadic
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {rank : ℕ}

def unitVolume : ℝ := Real.pi^2/2

theorem one_le_unitVolume : 1 ≤ unitVolume := by
  dsimp [unitVolume]
  nlinarith [Real.two_le_pi]

theorem ball_volume_eq (c : Domain) {r : ℝ} (hr : 0 ≤ r) :
    (domainMeasure (ball c r)).real univ = unitVolume*r^4 := by
  rw [domainMeasure, Measure.real, Measure.restrict_apply_univ,
    InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp), ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]
  norm_num [unitVolume, mul_comm]
  exact Or.inl (by positivity)

theorem coefficient_bound {t : ℝ} (ht : 0 < t) :
    64*(t^3)^2*(unitVolume*(t/2)^12)⁻¹*(unitVolume*t^12)^(5/6 : ℝ) ≤
      (512*t^2)^2 := by
  have hκ : 0 < unitVolume := lt_of_lt_of_le zero_lt_one one_le_unitVolume
  have hp : (unitVolume*t^12)^(5/6 : ℝ) ≤ unitVolume*t^10 := by
    rw [Real.mul_rpow hκ.le (by positivity)]
    have he : (t^12)^(5/6 : ℝ) = t^10 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      norm_num
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le one_le_unitVolume (by norm_num)) (by positivity)
  apply (mul_le_mul_of_nonneg_left hp (show 0 ≤ 64*(t^3)^2*(unitVolume*(t/2)^12)⁻¹ by positivity)).trans_eq
  field_simp
  ring

theorem step_bound (c : Domain) {t : ℝ} (ht : 0 < t)
    (f : Domain → MatrixFiber rank) (hf : ContDiff ℝ 1 f) :
    ‖mean (domainMeasure (ball c ((t/2)^3))) f - mean (domainMeasure (ball c (t^3))) f‖ ≤
      512*t^2*(eLpNorm (coordinateGradient f) 12 (domainMeasure (ball c (t^3)))).toReal := by
  have hs : 0 < (t/2)^3 := by positivity
  have hsr : (t/2)^3 ≤ t^3 := by gcongr; linarith
  have h := nested_mean_difference_twelve_sq c hs hsr f hf
  rw [ball_volume_eq c (by positivity), ball_volume_eq c (by positivity)] at h
  have he : ((t/2)^3)^4 = (t/2)^12 := by ring
  have he' : (t^3)^4 = t^12 := by ring
  rw [he,he'] at h
  have hb := mul_le_mul_of_nonneg_right (coefficient_bound ht)
    (sq_nonneg (eLpNorm (coordinateGradient f) 12 (domainMeasure (ball c (t^3)))).toReal)
  have hsq := h.trans hb
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  simpa only [mul_pow] using hsq

theorem norm_mean_unit_le (c : Domain) (f : Domain → MatrixFiber rank) (hf : Continuous f) :
    ‖mean (domainMeasure (ball c 1)) f‖ ≤
      (eLpNorm f 12 (domainMeasure (ball c 1))).toReal := by
  have h := (norm_mean_sq_le c (by norm_num) f hf).trans
    (mul_le_mul_of_nonneg_left (integral_sq_le_twelve c 1 f hf) (by positivity))
  rw [ball_volume_eq c (by norm_num), one_pow, mul_one] at h
  have hκ : unitVolume ≠ 0 := (lt_of_lt_of_le zero_lt_one one_le_unitVolume).ne'
  have hv : unitVolume⁻¹ * unitVolume^(5/6 : ℝ) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left
      (Real.rpow_le_self_of_one_le one_le_unitVolume (by norm_num))
      (inv_nonneg.mpr (zero_le_one.trans one_le_unitVolume))).trans_eq
    exact inv_mul_cancel₀ hκ
  apply (sq_le_sq₀ (norm_nonneg _) ENNReal.toReal_nonneg).mp
  apply h.trans
  simpa only [mul_assoc, one_mul] using mul_le_mul_of_nonneg_right hv
    (sq_nonneg (eLpNorm f 12 (domainMeasure (ball c 1))).toReal)

def radius (n : ℕ) : ℝ := ((1/2 : ℝ)^n)^3

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_le_one (n : ℕ) : radius n ≤ 1 := by
  exact pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

theorem radius_tendsto : Tendsto radius atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) < 1)).pow 3
  unfold radius
  simpa only [zero_pow (by norm_num : (3 : ℕ) ≠ 0)] using h

theorem means_step_geometric (c : Domain) (f : Domain → MatrixFiber rank) (hf : ContDiff ℝ 1 f)
    (n : ℕ) :
    dist (mean (domainMeasure (ball c (radius n))) f)
      (mean (domainMeasure (ball c (radius (n+1)))) f) ≤
        (512*(eLpNorm (coordinateGradient f) 12 (domainMeasure (ball c 1))).toReal)*(1/4 : ℝ)^n := by
  let g := coordinateGradient f
  have hnorm : (eLpNorm g 12 (domainMeasure (ball c (radius n)))).toReal ≤
      (eLpNorm g 12 (domainMeasure (ball c 1))).toReal := by
    apply ENNReal.toReal_mono (continuous_memLp_ball c 1 g (continuous_coordinateGradient hf) 12).eLpNorm_ne_top
    exact eLpNorm_mono_measure g (Measure.restrict_mono (ball_subset_ball (radius_le_one n)) le_rfl)
  have hstep := step_bound c (by positivity : (0 : ℝ) < (1/2)^n) f hf
  have hrad : radius (n+1) = (((1/2 : ℝ)^n)/2)^3 := by
    simp only [radius, pow_succ]
    ring
  rw [hrad, dist_eq_norm, norm_sub_rev]
  apply hstep.trans
  have hmul := mul_le_mul_of_nonneg_left hnorm
    (show 0 ≤ 512*((1/2 : ℝ)^n)^2 by positivity)
  have he : (((1/2 : ℝ)^n)^2) = (1/4 : ℝ)^n := by
    rw [pow_two, ← mul_pow]
    norm_num
  calc
    _ ≤ 512*((1/2 : ℝ)^n)^2*(eLpNorm g 12 (domainMeasure (ball c 1))).toReal := hmul
    _ = _ := by rw [he]; ring

/-- An actual smooth pointwise estimate from W1,12 data on the unit ball.
Only its value and genuine derivative L12 norms occur on the right. -/
theorem norm_value_le (c : Domain) (f : Domain → MatrixFiber rank) (hf : ContDiff ℝ 1 f) :
    ‖f c‖ ≤ (eLpNorm f 12 (domainMeasure (ball c 1))).toReal +
      (2048/3 : ℝ)*(eLpNorm (coordinateGradient f) 12 (domainMeasure (ball c 1))).toReal := by
  have hlim := mean_tendsto_value c radius radius_pos radius_tendsto f hf.continuous
  have hd := dist_le_of_le_geometric_of_tendsto₀ (r := (1/4 : ℝ))
    (C := 512*(eLpNorm (coordinateGradient f) 12 (domainMeasure (ball c 1))).toReal)
    (by norm_num) (means_step_geometric c f hf) hlim
  have hzero : radius 0 = 1 := by norm_num [radius]
  rw [hzero] at hd
  have htri : ‖f c‖ ≤ ‖mean (domainMeasure (ball c 1)) f‖ +
      dist (mean (domainMeasure (ball c 1)) f) (f c) := by
    have hh := dist_triangle (f c) (mean (domainMeasure (ball c 1)) f) 0
    rw [dist_zero_right, dist_zero_right, dist_comm (f c), add_comm] at hh
    exact hh
  apply htri.trans
  have hh := add_le_add (norm_mean_unit_le c f hf.continuous) hd
  convert hh using 1
  ring

end
end YangMillsUniqueness.Spatial.BallBoundedPotentialUnit
