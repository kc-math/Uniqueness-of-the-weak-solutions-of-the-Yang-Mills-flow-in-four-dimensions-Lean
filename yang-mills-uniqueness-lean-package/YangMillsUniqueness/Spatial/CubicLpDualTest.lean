import YangMillsUniqueness.Spatial.NewtonConvolutionSymmetry

/-!
# The explicit cubic dual test

The genuine function `|u| u` is integrable when `u` is in L2 and is in
L(3/2) when `u` is in L3. Its exact norm and integral identities implement
the L3 duality argument without postulating an abstract dual operator.
-/

namespace YangMillsUniqueness.Spatial.CubicLpDualTest
noncomputable section
open MeasureTheory Geometry Set Metric Filter Function
open WeakCoulombAlignment
open scoped ENNReal NNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

def dual (u : Domain → ℝ) (x : Domain) : ℝ := ‖u x‖*u x

theorem norm_dual (u : Domain → ℝ) (x : Domain) : ‖dual u x‖ = ‖u x‖^2 := by
  simp only [dual,norm_mul,norm_norm,pow_two]

theorem mul_dual (u : Domain → ℝ) (x : Domain) : u x*dual u x = ‖u x‖^3 := by
  unfold dual
  have hsq : (u x)^2 = ‖u x‖^2 := by simp only [Real.norm_eq_abs,sq_abs]
  calc
    _ = ‖u x‖*(u x)^2 := by ring
    _ = ‖u x‖*‖u x‖^2 := by rw [hsq]
    _ = _ := by ring

theorem dual_integrable {u : Domain → ℝ} (hu : MemLp u 2 (volume : Measure Domain)) :
    Integrable (dual u) volume := by
  apply (hu.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).mono'
    (hu.aestronglyMeasurable.norm.mul hu.aestronglyMeasurable)
  exact Eventually.of_forall fun x => (norm_dual u x).le

theorem dual_eLpNorm (u : Domain → ℝ) (hum : AEStronglyMeasurable u volume) :
    eLpNorm (dual u) (3/2) volume = (eLpNorm u 3 volume)^2 := by
  calc
    _ = eLpNorm (fun x => ‖u x‖^2) (3/2) volume := eLpNorm_congr_norm_ae
      (hum.norm.mul hum) (hum.norm.pow 2)
      (Eventually.of_forall fun x => by
        change ‖dual u x‖ = ‖‖u x‖^2‖
        rw [norm_dual,Real.norm_of_nonneg (sq_nonneg _)])
    _ = _ := by
      have h := eLpNorm_norm_rpow (μ := (volume : Measure Domain)) (p := (3/2 : ℝ≥0∞)) u hum (by norm_num : 0 < (2 : ℝ))
      norm_num at h ⊢
      rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num)] at h
      exact h

theorem dual_memLp {u : Domain → ℝ} (hu : MemLp u 3 (volume : Measure Domain)) :
    MemLp (dual u) (3/2) volume := by
  change eLpNorm (dual u) (3/2) volume < ∞
  rw [dual_eLpNorm _ hu.aestronglyMeasurable]
  exact ENNReal.pow_lt_top hu

def normThree (u : Domain → ℝ) : ℝ := (eLpNorm u 3 volume).toReal

theorem normThree_nonneg (u : Domain → ℝ) : 0 ≤ normThree u := ENNReal.toReal_nonneg

theorem normThree_cube {u : Domain → ℝ} (hu : MemLp u 3 (volume : Measure Domain)) :
    (normThree u)^3 = ∫ x, ‖u x‖^3 := by
  have h := hu.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_natCast,Real.rpow_ofNat] at h
  have hp : 0 ≤ ∫ x, ‖u x‖^3 := integral_nonneg (fun x => by positivity)
  have hr : 0 ≤ (∫ x, ‖u x‖^3)^(1/3 : ℝ) := Real.rpow_nonneg hp _
  unfold normThree
  rw [h,ENNReal.toReal_ofReal hr]
  simpa only [one_div,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hp (by norm_num : (3 : ℕ) ≠ 0)

theorem dual_norm_toReal (u : Domain → ℝ) (hum : AEStronglyMeasurable u volume) :
    (eLpNorm (dual u) (3/2) volume).toReal = (normThree u)^2 := by
  rw [dual_eLpNorm _ hum,ENNReal.toReal_pow]
  rfl

/-- A bounded L2 function has the preliminary cubic integrability needed by the dual test. -/
theorem memLp_three_of_bounded {u : Domain → ℝ} (hu : MemLp u 2 (volume : Measure Domain))
    (M : ℝ) (hb : ∀ᵐ x ∂(volume : Measure Domain), ‖u x‖ ≤ M) :
    MemLp u 3 volume := by
  apply (integrable_norm_rpow_iff hu.aestronglyMeasurable (by norm_num : (3 : ℝ≥0∞) ≠ 0)
    (by norm_num)).mp
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_natCast,Real.rpow_ofNat]
  have hm : AEStronglyMeasurable (fun x => ‖u x‖^3) volume := hu.aestronglyMeasurable.norm.pow 3
  apply ((hu.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul M).mono' hm
  filter_upwards [hb] with x hx
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
  nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg ‖u x‖)]

end
end YangMillsUniqueness.Spatial.CubicLpDualTest
