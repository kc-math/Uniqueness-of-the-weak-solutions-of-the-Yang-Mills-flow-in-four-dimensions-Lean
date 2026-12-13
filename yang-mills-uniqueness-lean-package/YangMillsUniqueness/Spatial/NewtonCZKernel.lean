import YangMillsUniqueness.Spatial.BallBoundedPotentialUnit
import YangMillsUniqueness.Spatial.FourDimensionalNewtonKernelRegularity
import YangMillsUniqueness.Reuse.Carleson.TwoSidedCarleson.WeakCalderonZygmund
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Actual two-sided Calderon--Zygmund data for the Newton Hessian

The measure and kernel in this file are the actual Lebesgue measure and
the computed Hessian of `||x||^-2`. The doubling and kernel estimates are
proved here, rather than supplied as assumptions of the singular-integral
theorem. Boundedness of the corresponding singular integral is a separate
step.
-/

namespace YangMillsUniqueness.Spatial.NewtonCZKernel
noncomputable section
open MeasureTheory Geometry Set Metric Function
open WeakCoulombAlignment BallBoundedPotentialUnit FourDimensionalNewtonKernel
open FourDimensionalNewtonKernelRegularity
open scoped ENNReal NNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

/-- The actual complexified, unnormalised Newton Hessian coefficient. -/
def complexKernel (i j : Fin 4) (x y : Domain) : ℂ := kernel i j x y

theorem finrank_domain : Module.finrank ℝ Domain = 4 := by simp [Domain]

instance domainDoubling : DoublingMeasure Domain (defaultA 4 : ℕ) where
  toIsDoubling := by
    simpa only [finrank_domain, defaultA, Nat.cast_pow, Nat.cast_ofNat] using
      (inferInstance : (volume : Measure Domain).IsDoubling (2 ^ Module.finrank ℝ Domain))

theorem real_vol_eq (x y : Domain) : Real.vol x y = unitVolume * dist x y ^ 4 := by
  simpa only [Real.vol, domainMeasure, Measure.real, Measure.restrict_apply_univ] using
    ball_volume_eq x (dist_nonneg : 0 ≤ dist x y)

theorem unitVolume_pos : 0 < unitVolume := lt_of_lt_of_le zero_lt_one one_le_unitVolume

theorem unitVolume_le_eight : unitVolume ≤ 8 := by
  dsimp [unitVolume]
  nlinarith [Real.pi_pos, Real.pi_lt_four]

theorem kernel_constant_bound : 2304 * unitVolume ≤ (C_K 4 : ℝ) := by
  have h := unitVolume_le_eight
  norm_num [C_K]
  linarith

theorem measurable_complexKernel (i j : Fin 4) :
    Measurable (uncurry (complexKernel i j)) := by
  unfold complexKernel kernel hessian potential squareNorm uncurry
  fun_prop

theorem complexKernel_self (i j : Fin 4) (x : Domain) : complexKernel i j x x = 0 := by
  simp [complexKernel,kernel,hessian,potential,squareNorm]

theorem norm_complexKernel (i j : Fin 4) (x y : Domain) :
    ‖complexKernel i j x y‖ = ‖kernel i j x y‖ := Complex.norm_real _

theorem norm_complexKernel_sub (i j : Fin 4) (x y x' y' : Domain) :
    ‖complexKernel i j x y - complexKernel i j x' y'‖ =
      ‖kernel i j x y - kernel i j x' y'‖ := by
  rw [complexKernel,complexKernel,← Complex.ofReal_sub,Complex.norm_real]

theorem norm_le (i j : Fin 4) (x y : Domain) :
    ‖complexKernel i j x y‖ ≤ (C_K 4 : ℝ) / Real.vol x y := by
  by_cases hxy : x = y
  · subst y
    simp [complexKernel_self,real_vol_eq]
  have hr : 0 < dist x y := dist_pos.mpr hxy
  rw [norm_complexKernel,real_vol_eq]
  calc
    _ ≤ 10 / dist x y ^ 4 := norm_kernel_le i j hxy
    _ ≤ (C_K 4 : ℝ) / (unitVolume * dist x y ^ 4) := by
      apply (div_le_div_iff₀ (by positivity) (mul_pos unitVolume_pos (pow_pos hr 4))).2
      have hc : 10 * unitVolume ≤ (C_K 4 : ℝ) := by
        nlinarith [kernel_constant_bound,unitVolume_pos]
      nlinarith [pow_pos hr 4]

/-- The Lipschitz kernel estimate implies the exponent `1/4` used by Carleson. -/
theorem holder_coefficient {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (hdr : 2*d ≤ r) :
    (2304/r^5)*d ≤ (d/r)^((4 : ℝ)⁻¹) * ((C_K 4 : ℝ)/(unitVolume*r^4)) := by
  have ht : d/r ≤ 1 := (div_le_one hr).2 (by linarith)
  have hp := Real.self_le_rpow_of_le_one (div_nonneg hd hr.le) ht
    (show (4 : ℝ)⁻¹ ≤ 1 by norm_num)
  have hc : 2304/r^4 ≤ (C_K 4 : ℝ)/(unitVolume*r^4) := by
    apply (div_le_div_iff₀ (by positivity) (mul_pos unitVolume_pos (pow_pos hr 4))).2
    nlinarith [kernel_constant_bound,pow_pos hr 4]
  calc
    _ = (d/r)*(2304/r^4) := by field_simp
    _ ≤ (d/r)^((4 : ℝ)⁻¹)*(2304/r^4) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg (div_nonneg hd hr.le) _)

theorem norm_sub_right_le (i j : Fin 4) {x y y' : Domain}
    (h : 2 * dist y y' ≤ dist x y) :
    ‖complexKernel i j x y - complexKernel i j x y'‖ ≤
      (dist y y' / dist x y)^((4 : ℝ)⁻¹) * ((C_K 4 : ℝ)/Real.vol x y) := by
  by_cases hxy : x = y
  · subst x
    have hyy' : y = y' := dist_eq_zero.mp (by simp only [dist_self] at h; nlinarith [dist_nonneg (x := y) (y := y')])
    subst y'
    simp
  rw [norm_complexKernel_sub, norm_sub_rev, real_vol_eq]
  exact (kernel_difference_right_le i j hxy (by rw [dist_comm]; linarith)).trans
    (by simpa only [dist_comm y' y] using
      holder_coefficient (dist_pos.mpr hxy) dist_nonneg h)

theorem norm_sub_left_le (i j : Fin 4) {x x' y : Domain}
    (h : 2 * dist x x' ≤ dist x y) :
    ‖complexKernel i j x y - complexKernel i j x' y‖ ≤
      (dist x x' / dist x y)^((4 : ℝ)⁻¹) * ((C_K 4 : ℝ)/Real.vol x y) := by
  by_cases hxy : x = y
  · subst y
    have hxx' : x = x' := dist_eq_zero.mp (by simp only [dist_self] at h; nlinarith [dist_nonneg (x := x) (y := x')])
    subst x'
    simp
  rw [norm_complexKernel_sub, norm_sub_rev, real_vol_eq]
  exact (kernel_difference_left_le i j hxy (by rw [dist_comm]; linarith)).trans
    (by simpa only [dist_comm x' x] using
      holder_coefficient (dist_pos.mpr hxy) dist_nonneg h)

instance oneSidedKernel (i j : Fin 4) : IsOneSidedKernel 4 (complexKernel i j) where
  measurable_K := measurable_complexKernel i j
  norm_K_le_vol_inv := norm_le i j
  norm_K_sub_le := norm_sub_right_le i j

theorem enorm_sub_left_le (i j : Fin 4) {x x' y : Domain}
    (h : 2 * dist x x' ≤ dist x y) :
    ‖complexKernel i j x y - complexKernel i j x' y‖ₑ ≤
      (edist x x' / edist x y)^((4 : ℝ)⁻¹) * ((C_K 4 : ℝ≥0∞)/vol x y) := by
  by_cases hxy : x = y
  · subst y
    have hxx' : x = x' := dist_eq_zero.mp (by simp only [dist_self] at h; nlinarith [dist_nonneg (x := x) (y := x')])
    subst x'
    simp
  have hr := dist_pos.mpr hxy
  have hv : 0 < Real.vol x y := by rw [real_vol_eq]; exact mul_pos unitVolume_pos (pow_pos hr 4)
  have hb := ENNReal.ofReal_le_ofReal (norm_sub_left_le i j h)
  rw [ofReal_norm,ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg dist_nonneg hr.le) _),
    ← ENNReal.ofReal_rpow_of_nonneg (div_nonneg dist_nonneg hr.le) (by norm_num),
    ENNReal.ofReal_div_of_pos hr,ENNReal.ofReal_div_of_pos hv,
    ENNReal.ofReal_coe_nnreal,ofReal_vol,← edist_dist,← edist_dist] at hb
  exact hb

instance twoSidedKernel (i j : Fin 4) : IsTwoSidedKernel 4 (complexKernel i j) where
  enorm_K_sub_le' := enorm_sub_left_le i j

end
end YangMillsUniqueness.Spatial.NewtonCZKernel
