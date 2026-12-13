import YangMillsUniqueness.Spatial.WeakCoulombAlignment
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Radial collar reflection maps

These are the actual Euclidean maps used to extend a smooth field across
a sphere. Their radial slope is -k and their tangential derivative is
the scalar radial factor. In particular the k=1,2 derivative combination
with coefficients 3,-2 matches the identity at the sphere.
-/

namespace YangMillsUniqueness.Spatial.RadialCollarMaps
noncomputable section
open WeakCoulombAlignment Set Metric
open scoped Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 800000

def radialMap (x₀ : Domain) (r k : ℝ) (x : Domain) : Domain :=
  x₀ + (((k + 1) * r / ‖x - x₀‖) - k) • (x - x₀)

def radialProjection (x₀ x : Domain) : Domain →L[ℝ] Domain :=
  (‖x - x₀‖ ^ 2)⁻¹ • (innerSL ℝ (x - x₀)).smulRight (x - x₀)

@[simp] theorem radialProjection_apply (x₀ x v : Domain) :
    radialProjection x₀ x v = ((‖x - x₀‖ ^ 2)⁻¹ * inner ℝ (x - x₀) v) • (x - x₀) := by
  simp only [radialProjection, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]

def radialDerivative (x₀ : Domain) (r k : ℝ) (x : Domain) : Domain →L[ℝ] Domain :=
  (((k + 1) * r / ‖x - x₀‖) - k) • ContinuousLinearMap.id ℝ Domain -
    ((k + 1) * r / ‖x - x₀‖) • radialProjection x₀ x

/-- The norm is smooth off the centre, so the complete radial formula is smooth there. -/
theorem contDiffAt_radialMap (x₀ : Domain) (r k : ℝ) {x : Domain}
    (hx : x ≠ x₀) {n : WithTop ℕ∞} : ContDiffAt ℝ n (radialMap x₀ r k) x := by
  have hsub : ContDiffAt ℝ n (fun y : Domain => y - x₀) x :=
    contDiffAt_id.sub contDiffAt_const
  have hn := hsub.norm ℝ (sub_ne_zero.mpr hx)
  exact contDiffAt_const.add
    (((contDiffAt_const.div hn (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))).sub
      contDiffAt_const).smul hsub)

/-- The derivative of the actual radius, written as a real Hilbert functional. -/
theorem hasFDerivAt_radius (x₀ : Domain) {x : Domain} (hx : x ≠ x₀) :
    HasFDerivAt (fun y : Domain => ‖y - x₀‖)
      (‖x - x₀‖⁻¹ • innerSL ℝ (x - x₀)) x := by
  have hn : ‖x - x₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have hsub := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const x₀
  have hsq : HasFDerivAt (fun y : Domain => ‖y - x₀‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - x₀)) x := by
    simpa only [id_eq, ContinuousLinearMap.comp_id, two_smul] using hsub.norm_sq
  have hs := hsq.sqrt (pow_ne_zero 2 hn)
  have he : (1 / (2 * Real.sqrt (‖x - x₀‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ (x - x₀)) =
      ‖x - x₀‖⁻¹ • innerSL ℝ (x - x₀) := by
    rw [Real.sqrt_sq (norm_nonneg _), smul_smul]
    congr 1
    field_simp
  rw [he] at hs
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hs

/-- The full actual derivative off the centre. -/
theorem hasFDerivAt_radialMap (x₀ : Domain) (r k : ℝ) {x : Domain} (hx : x ≠ x₀) :
    HasFDerivAt (radialMap x₀ r k) (radialDerivative x₀ r k x) x := by
  have hn : ‖x - x₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have hscalar : HasDerivAt (fun t : ℝ => (k + 1) * r / t - k)
      (-((k + 1) * r) / ‖x - x₀‖ ^ 2) ‖x - x₀‖ := by
    have hh : HasDerivAt (fun t : ℝ => (k+1)*r/t)
        (-((k+1)*r)/‖x-x₀‖^2) ‖x-x₀‖ := by
      simpa only [Pi.div_def, id_eq, zero_mul, mul_one, zero_sub] using
        (hasDerivAt_const ‖x-x₀‖ ((k+1)*r)).div (hasDerivAt_id ‖x-x₀‖) hn
    exact HasDerivAt.sub_const k hh
  have hc := hscalar.comp_hasFDerivAt x (hasFDerivAt_radius x₀ hx)
  have h := (hc.smul ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x₀)).const_add x₀
  dsimp only [Function.comp_apply, Pi.smul_apply, id_eq] at h
  have he : (((k + 1) * r / ‖x - x₀‖ - k) • ContinuousLinearMap.id ℝ Domain +
      ((-((k + 1) * r) / ‖x - x₀‖ ^ 2) • ‖x - x₀‖⁻¹ •
        innerSL ℝ (x - x₀)).smulRight (x - x₀)) = radialDerivative x₀ r k x := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [radialDerivative, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, radialProjection_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul, smul_eq_mul]
    simp only [sub_eq_add_neg, ← neg_smul]
    congr 1
    congr 1
    field_simp
  rw [he] at h
  exact h

theorem fderiv_radialMap (x₀ : Domain) (r k : ℝ) {x : Domain} (hx : x ≠ x₀) :
    fderiv ℝ (radialMap x₀ r k) x = radialDerivative x₀ r k x :=
  (hasFDerivAt_radialMap x₀ r k hx).fderiv

theorem radialMap_eq_self_of_norm_eq (x₀ : Domain) {r k : ℝ} (hr : 0 < r)
    {x : Domain} (hx : ‖x - x₀‖ = r) : radialMap x₀ r k x = x := by
  rw [radialMap, hx, mul_div_cancel_right₀ _ hr.ne', add_sub_cancel_left, one_smul]
  abel

theorem radialDerivative_sphere (x₀ : Domain) {r k : ℝ} (hr : 0 < r)
    {x : Domain} (hx : ‖x - x₀‖ = r) :
    radialDerivative x₀ r k x =
      ContinuousLinearMap.id ℝ Domain - (k + 1) • radialProjection x₀ x := by
  rw [radialDerivative, hx, mul_div_cancel_right₀ _ hr.ne', add_sub_cancel_left, one_smul]

theorem hasFDerivAt_radialMap_sphere (x₀ : Domain) {r k : ℝ} (hr : 0 < r)
    {x : Domain} (hx : ‖x - x₀‖ = r) :
    HasFDerivAt (radialMap x₀ r k)
      (ContinuousLinearMap.id ℝ Domain - (k + 1) • radialProjection x₀ x) x := by
  have hne : x ≠ x₀ := by
    intro h
    have hz : ‖x - x₀‖ = 0 := by simp only [h, sub_self, norm_zero]
    linarith
  simpa only [radialDerivative_sphere x₀ hr hx] using hasFDerivAt_radialMap x₀ r k hne

theorem derivative_combination_sphere (x₀ : Domain) {r : ℝ} (hr : 0 < r)
    {x : Domain} (hx : ‖x - x₀‖ = r) :
    (3 : ℝ) • fderiv ℝ (radialMap x₀ r 1) x -
      (2 : ℝ) • fderiv ℝ (radialMap x₀ r 2) x = ContinuousLinearMap.id ℝ Domain := by
  rw [(hasFDerivAt_radialMap_sphere x₀ hr hx (k := 1)).fderiv,
    (hasFDerivAt_radialMap_sphere x₀ hr hx (k := 2)).fderiv]
  module

@[simp] theorem radialMap_sub (x₀ : Domain) (r k : ℝ) (x : Domain) :
    radialMap x₀ r k x - x₀ = (((k + 1) * r / ‖x - x₀‖) - k) • (x - x₀) := by
  simp only [radialMap, add_sub_cancel_left]

/-- The radius is affine where the reflected radius is nonnegative. -/
theorem norm_radialMap_sub (x₀ : Domain) {r k : ℝ} {x : Domain} (hx : x ≠ x₀)
    (hpos : 0 ≤ (k + 1) * r - k * ‖x - x₀‖) :
    ‖radialMap x₀ r k x - x₀‖ = (k + 1) * r - k * ‖x - x₀‖ := by
  have hn : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have heq : (k + 1) * r / ‖x - x₀‖ - k =
      ((k + 1) * r - k * ‖x - x₀‖) / ‖x - x₀‖ := by
    field_simp
  rw [radialMap_sub, heq, norm_smul, Real.norm_of_nonneg (div_nonneg hpos hn.le),
    div_mul_cancel₀ _ hn.ne']

/-- Both reflection slopes used by the extension send the closed outer
collar into the closed inner annulus with radii r/2 and r. -/
theorem collar_radius_bounds (x₀ : Domain) {r k : ℝ} (hr : 0 < r)
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) {x : Domain}
    (hxr : r ≤ ‖x - x₀‖) (hxR : ‖x - x₀‖ ≤ 5 * r / 4) :
    r / 2 ≤ ‖radialMap x₀ r k x - x₀‖ ∧ ‖radialMap x₀ r k x - x₀‖ ≤ r := by
  have hx : x ≠ x₀ := by
    intro h
    simp only [h, sub_self, norm_zero] at hxr
    linarith
  have hlow : r / 2 ≤ (k + 1) * r - k * ‖x - x₀‖ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk₂) (sub_nonneg.mpr hxr)]
  have hupp : (k + 1) * r - k * ‖x - x₀‖ ≤ r := by
    nlinarith [mul_nonneg (show 0 ≤ k by linarith) (sub_nonneg.mpr hxr)]
  rw [norm_radialMap_sub x₀ hx (by linarith)]
  exact ⟨hlow, hupp⟩

/-- At every point strictly outside the sphere, the reflected point is
strictly inside the original ball. -/
theorem radialMap_mem_ball (x₀ : Domain) {r k : ℝ} (hr : 0 < r)
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) {x : Domain}
    (hxr : r < ‖x - x₀‖) (hxR : ‖x - x₀‖ ≤ 5 * r / 4) :
    radialMap x₀ r k x ∈ ball x₀ r := by
  have hb := collar_radius_bounds x₀ hr hk₁ hk₂ hxr.le hxR
  have hx : x ≠ x₀ := by
    intro h
    simp only [h, sub_self, norm_zero] at hxr
    linarith
  have hp : 0 ≤ (k + 1) * r - k * ‖x - x₀‖ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk₂) (sub_nonneg.mpr hxr.le)]
  rw [mem_ball, dist_eq_norm, norm_radialMap_sub x₀ hx hp]
  nlinarith [mul_pos (show 0 < k by linarith) (sub_pos.mpr hxr)]

/-- The inverse affine radial slope is 1/k. Positivity excludes folding
through the centre and is satisfied throughout the collar above. -/
theorem radialMap_inverse (x₀ : Domain) {r k : ℝ} (hk : k ≠ 0)
    {x : Domain} (hx : x ≠ x₀)
    (hpos : 0 < (k + 1) * r - k * ‖x - x₀‖) :
    radialMap x₀ r (1 / k) (radialMap x₀ r k x) = x := by
  have hn : ‖x - x₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  rw [radialMap, norm_radialMap_sub x₀ hx hpos.le, radialMap_sub, smul_smul]
  have heq : (((1 / k + 1) * r / ((k + 1) * r - k * ‖x - x₀‖)) - 1 / k) *
      (((k + 1) * r / ‖x - x₀‖) - k) = 1 := by
    generalize hd : (k + 1) * r - k * ‖x - x₀‖ = d at hpos ⊢
    field_simp [hk, hn, hpos.ne']
    rw [← hd]
    ring
  rw [heq, one_smul]
  abel

/-- The radial rank-one projection has its genuine operator norm one
away from the centre. -/
theorem norm_radialProjection (x₀ : Domain) {x : Domain} (hx : x ≠ x₀) :
    ‖radialProjection x₀ x‖ = 1 := by
  have hn : ‖x - x₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  rw [radialProjection, norm_smul, ContinuousLinearMap.norm_smulRight_apply,
    innerSL_apply_norm, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  field_simp

/-- A uniform derivative bound for every exterior point, for all slopes
between zero and two. The collar upper radius is not needed here. -/
theorem norm_fderiv_radialMap_le (x₀ : Domain) {r k : ℝ} (hr : 0 < r)
    (hk₀ : 0 ≤ k) (hk₂ : k ≤ 2) {x : Domain} (hxr : r ≤ ‖x - x₀‖) :
    ‖fderiv ℝ (radialMap x₀ r k) x‖ ≤ 8 := by
  have hn : 0 < ‖x - x₀‖ := hr.trans_le hxr
  have hx : x ≠ x₀ := sub_ne_zero.mp (norm_ne_zero_iff.mp hn.ne')
  have hβ₀ : 0 ≤ (k + 1) * r / ‖x - x₀‖ :=
    div_nonneg (mul_nonneg (by linarith) hr.le) hn.le
  have hβ₃ : (k + 1) * r / ‖x - x₀‖ ≤ 3 := by
    apply (div_le_iff₀ hn).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hk₂) hr.le]
  have hc : |(k + 1) * r / ‖x - x₀‖ - k| ≤ 3 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [fderiv_radialMap x₀ r k hx, radialDerivative]
  calc
    _ ≤ ‖(((k + 1) * r / ‖x - x₀‖) - k) • ContinuousLinearMap.id ℝ Domain‖ +
        ‖((k + 1) * r / ‖x - x₀‖) • radialProjection x₀ x‖ := norm_sub_le _ _
    _ = |(k + 1) * r / ‖x - x₀‖ - k| + (k + 1) * r / ‖x - x₀‖ := by
      rw [norm_smul, norm_smul, ContinuousLinearMap.norm_id,
        norm_radialProjection x₀ hx, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_of_nonneg hβ₀]
    _ ≤ 8 := by linarith

/-- Differentiability is available at every exterior point used by the extension. -/
theorem differentiableAt_radialMap (x₀ : Domain) (r k : ℝ) {x : Domain} (hx : x ≠ x₀) :
    DifferentiableAt ℝ (radialMap x₀ r k) x :=
  (hasFDerivAt_radialMap x₀ r k hx).differentiableAt

/-- The total map is Borel measurable, including its explicitly defined
value at the centre, where smoothness is not claimed. -/
theorem measurable_radialMap (x₀ : Domain) (r k : ℝ) : Measurable (radialMap x₀ r k) := by
  unfold radialMap
  fun_prop

end
end YangMillsUniqueness.Spatial.RadialCollarMaps
