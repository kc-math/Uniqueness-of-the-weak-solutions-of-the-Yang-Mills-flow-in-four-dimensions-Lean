import YangMillsUniqueness.Spatial.NewtonCompactHessianThree
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Actual scalar ball scaling

The affine pullback `u(r x)` has its genuine derivative jets computed.
The actual Haar homothety formula transfers integrals and L3 seminorms
between the unit ball and a positive-radius ball. The final theorem is
an estimate-transfer reduction; its unit-ball estimate is an explicit
premise to be discharged by the independently constructed Neumann proof.
-/

namespace YangMillsUniqueness.Spatial.ScalarBallScaling
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment NewtonFundamentalSolutionDistribution NewtonCompactHessianIdentity
open scoped ENNReal NNReal Topology ContDiff Pointwise
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000

def dilation (r : ℝ) (x : Domain) : Domain := r • x
def pullback (r : ℝ) (u : Domain → ℝ) : Domain → ℝ := u ∘ dilation r

theorem contDiff_pullback (r : ℝ) {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (pullback r u) := hu.comp (contDiff_id.const_smul r)

theorem hasFDerivAt_dilation (r : ℝ) (x : Domain) :
    HasFDerivAt (dilation r) (r • ContinuousLinearMap.id ℝ Domain) x :=
  (hasFDerivAt_id (𝕜 := ℝ) x).const_smul r

theorem fderiv_pullback (r : ℝ) {u : Domain → ℝ} {x : Domain}
    (hu : DifferentiableAt ℝ u (r • x)) :
    fderiv ℝ (pullback r u) x = r • fderiv ℝ u (r • x) := by
  have h := hu.hasFDerivAt.comp x (hasFDerivAt_dilation r x)
  change HasFDerivAt (pullback r u) _ x at h
  rw [h.fderiv]
  ext v
  simp only [ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_smul]

theorem derivative_pullback (r : ℝ) {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (i : Fin 4) :
    derivative (pullback r u) i = fun x => r*derivative u i (r • x) := by
  funext x
  rw [derivative,testDerivative,fderiv_pullback r (hu.differentiable (by simp) (r • x))]
  rfl

theorem second_pullback (r : ℝ) {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (i j : Fin 4) :
    second (pullback r u) i j = fun x => r^2*second u i j (r • x) := by
  unfold second
  rw [derivative_pullback r hu j]
  have he : (fun x => r*derivative u j (r • x)) = r • pullback r (derivative u j) := rfl
  rw [he]
  funext x
  have hd := (contDiff_pullback r (smooth_derivative hu j)).differentiable (by simp) x
  rw [derivative,testDerivative,(hd.hasFDerivAt.const_smul r).fderiv,
    smul_apply,smul_eq_mul]
  change r*derivative (pullback r (derivative u j)) i x = _
  rw [derivative_pullback r (smooth_derivative hu j) i]
  ring

theorem laplacian_pullback (r : ℝ) {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    laplacian (pullback r u) = fun x => r^2*laplacian u (r • x) := by
  funext x
  change (∑ i : Fin 4, second (pullback r u) i i x) = _
  simp_rw [second_pullback r hu]
  rw [laplacian,Finset.mul_sum]
  rfl

theorem hessian_pullback (r : ℝ) {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    NewtonCompactHessianThree.hessian (pullback r u) =
      fun x => r^2 • NewtonCompactHessianThree.hessian u (r • x) := by
  funext x
  ext i j
  simp only [NewtonCompactHessianThree.hessian,PiLp.smul_apply,second_pullback r hu,smul_eq_mul]

theorem normal_pullback {r : ℝ} (hr : 0 < r) {u : Domain → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : ∀ y, ‖y‖=r → fderiv ℝ u y y=0) :
    ∀ x, ‖x‖=1 → fderiv ℝ (pullback r u) x x=0 := by
  intro x hx
  have hyn : ‖r • x‖=r := by rw [norm_smul,Real.norm_of_nonneg hr.le,hx,mul_one]
  have h := hν (r • x) hyn
  rw [map_smul] at h
  rw [fderiv_pullback r (hu.differentiable (by simp) (r • x)),smul_apply]
  exact h

theorem integral_pullback_ball {r : ℝ} (hr : 0 < r) (u : Domain → ℝ) :
    (∫ x in ball (0 : Domain) 1, pullback r u x) =
      (r^4)⁻¹*(∫ y in ball (0 : Domain) r, u y) := by
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure Domain) u
    (ball (0 : Domain) 1) hr
  simpa only [pullback,dilation,Function.comp_def,smul_unitBall_of_pos hr,
    show Module.finrank ℝ Domain=4 by simp [Domain],smul_eq_mul] using h

theorem mean_zero_pullback {r : ℝ} (hr : 0 < r) {u : Domain → ℝ}
    (hm : (∫ y in ball (0 : Domain) r, u y)=0) :
    (∫ x in ball (0 : Domain) 1, pullback r u x)=0 := by
  rw [integral_pullback_ball hr,hm,mul_zero]

def volumeFactor (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((r^4)⁻¹)

theorem preimage_ball {r : ℝ} (hr : 0 < r) :
    dilation r ⁻¹' ball (0 : Domain) r = ball (0 : Domain) 1 := by
  ext x
  simp only [mem_preimage,dilation,mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le]
  simpa only [mul_one] using (mul_lt_mul_iff_right₀ hr : r*‖x‖ < r*1 ↔ ‖x‖ < 1)

theorem map_ball {r : ℝ} (hr : 0 < r) :
    Measure.map (dilation r) (domainMeasure (ball (0 : Domain) 1)) =
      volumeFactor r • domainMeasure (ball (0 : Domain) r) := by
  have hm : Measurable (dilation r) := (continuous_id.const_smul r).measurable
  have h := Measure.restrict_map (μ := (volume : Measure Domain)) hm
    (measurableSet_ball : MeasurableSet (ball (0 : Domain) r))
  rw [preimage_ball hr] at h
  change ((Measure.map (fun x : Domain => r • x) volume).restrict (ball 0 r)) = _ at h
  rw [Measure.map_addHaar_smul volume hr.ne',Measure.restrict_smul] at h
  simpa only [domainMeasure,volumeFactor,show Module.finrank ℝ Domain=4 by simp [Domain],
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le 4))] using h.symm

theorem eLpNorm_pullback_ball {V : Type*} [NormedAddCommGroup V] {r : ℝ} (hr : 0 < r)
    (g : Domain → V) :
    eLpNorm (fun x => g (r • x)) 3 (domainMeasure (ball (0 : Domain) 1)) =
      (volumeFactor r)^((1/(3 : ℝ≥0∞)).toReal)*eLpNorm g 3 (domainMeasure (ball (0 : Domain) r)) := by
  have he : MeasurableEmbedding (dilation r) :=
    (Homeomorph.smul (Units.mk0 r hr.ne') : Domain ≃ₜ Domain).measurableEmbedding
  have h := he.eLpNorm_map_measure (g := g) (p := (3 : ℝ≥0∞))
    (μ := domainMeasure (ball (0 : Domain) 1))
  rw [map_ball hr,eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)] at h
  simpa only [Function.comp_def,dilation,smul_eq_mul] using h.symm

def secondNormFactor (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (r^2)*(volumeFactor r)^((1/(3 : ℝ≥0∞)).toReal)

theorem secondNormFactor_ne_zero {r : ℝ} (hr : 0 < r) : secondNormFactor r ≠ 0 := by
  unfold secondNormFactor volumeFactor
  apply mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr 2))
  exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hr 4))) ENNReal.ofReal_ne_top).ne'

theorem secondNormFactor_ne_top (r : ℝ) : secondNormFactor r ≠ ⊤ := by
  unfold secondNormFactor volumeFactor
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

theorem eLpNorm_scaled_pullback_ball {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℝ} (hr : 0 < r) (g : Domain → V) :
    eLpNorm (fun x => r^2 • g (r • x)) 3 (domainMeasure (ball (0 : Domain) 1)) =
      secondNormFactor r*eLpNorm g 3 (domainMeasure (ball (0 : Domain) r)) := by
  have h := eLpNorm_const_smul (r^2 : ℝ) (fun x => g (r • x)) (3 : ℝ≥0∞)
    (domainMeasure (ball (0 : Domain) 1))
  change eLpNorm (fun x => r^2 • g (r • x)) 3 (domainMeasure (ball (0 : Domain) 1)) = _ at h
  simpa only [← ofReal_norm,Real.norm_of_nonneg (sq_nonneg r),
    eLpNorm_pullback_ball hr,secondNormFactor,mul_assoc] using h

theorem hessian_norm_scaling {r : ℝ} (hr : 0 < r) {u : Domain → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    eLpNorm (NewtonCompactHessianThree.hessian (pullback r u)) 3 (domainMeasure (ball (0 : Domain) 1)) =
      secondNormFactor r*eLpNorm (NewtonCompactHessianThree.hessian u) 3 (domainMeasure (ball (0 : Domain) r)) := by
  rw [hessian_pullback r hu]
  exact eLpNorm_scaled_pullback_ball hr _

theorem laplacian_norm_scaling {r : ℝ} (hr : 0 < r) {u : Domain → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    eLpNorm (laplacian (pullback r u)) 3 (domainMeasure (ball (0 : Domain) 1)) =
      secondNormFactor r*eLpNorm (laplacian u) 3 (domainMeasure (ball (0 : Domain) r)) := by
  rw [laplacian_pullback r hu]
  exact eLpNorm_scaled_pullback_ball hr _

/-- Reduction from an actual unit-ball theorem; the positive scaling factor cancels exactly. -/
theorem transfer_unit_estimate (C : ℝ≥0∞)
    (hunit : ∀ (u : Domain → ℝ), ContDiff ℝ (⊤ : ℕ∞) u →
      (∀ x, ‖x‖=1 → fderiv ℝ u x x=0) → (∫ x in ball (0 : Domain) 1, u x)=0 →
      eLpNorm (NewtonCompactHessianThree.hessian u) 3 (domainMeasure (ball (0 : Domain) 1)) ≤
        C*eLpNorm (laplacian u) 3 (domainMeasure (ball (0 : Domain) 1)))
    {r : ℝ} (hr : 0 < r) {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : ∀ x, ‖x‖=r → fderiv ℝ u x x=0) (hm : (∫ x in ball (0 : Domain) r, u x)=0) :
    eLpNorm (NewtonCompactHessianThree.hessian u) 3 (domainMeasure (ball (0 : Domain) r)) ≤
      C*eLpNorm (laplacian u) 3 (domainMeasure (ball (0 : Domain) r)) := by
  have hb := hunit (pullback r u) (contDiff_pullback r hu) (normal_pullback hr hu hν)
    (mean_zero_pullback hr hm)
  rw [hessian_norm_scaling hr hu,laplacian_norm_scaling hr hu] at hb
  apply (ENNReal.mul_le_mul_iff_right (secondNormFactor_ne_zero hr) (secondNormFactor_ne_top r)).mp
  simpa only [mul_assoc,mul_comm,mul_left_comm] using hb

end
end YangMillsUniqueness.Spatial.ScalarBallScaling
