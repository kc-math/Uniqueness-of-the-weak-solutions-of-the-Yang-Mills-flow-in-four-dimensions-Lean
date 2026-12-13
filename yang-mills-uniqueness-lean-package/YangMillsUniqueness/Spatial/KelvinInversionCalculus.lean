import YangMillsUniqueness.Spatial.FourDimensionalNewtonKernel
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Actual Kelvin inversion and its first differential

The map is the concrete inversion `x / ||x||^2`. Its derivative and the
unit-sphere value and Neumann first-derivative matching are conclusions
of the actual product and chain rules.
-/

namespace YangMillsUniqueness.Spatial.KelvinInversionCalculus
noncomputable section
open Geometry Set Filter
open WeakCoulombAlignment FourDimensionalNewtonKernel
open scoped Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

def inversion (x : Domain) : Domain := potential x • x

theorem inversion_eq : inversion = EuclideanGeometry.inversion (0 : Domain) 1 := by
  funext x
  simp only [inversion,EuclideanGeometry.inversion,dist_zero_right,vsub_eq_sub,sub_zero,
    vadd_eq_add,add_zero,potential,squareNorm,one_div,inv_pow]

theorem inversion_inversion (x : Domain) : inversion (inversion x) = x := by
  rw [inversion_eq]
  exact EuclideanGeometry.inversion_inversion 0 (by norm_num) x

theorem norm_inversion (x : Domain) : ‖inversion x‖ = ‖x‖⁻¹ := by
  have h := EuclideanGeometry.dist_inversion_center (0 : Domain) x 1
  simpa only [← inversion_eq,dist_zero_right,one_pow,one_div] using h

theorem inversion_ne_zero {x : Domain} (hx : x ≠ 0) : inversion x ≠ 0 := by
  intro h
  have hi := inversion_inversion x
  rw [h] at hi
  simp only [inversion,potential,squareNorm,norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    inv_zero,zero_smul] at hi
  exact hx hi.symm

theorem contDiffAt_inversion {x : Domain} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) inversion x :=
  (contDiffAt_potential hx).smul contDiffAt_id

/-- The genuine orthogonal rank-one projection onto the line through `x`. -/
def projection (x : Domain) : Domain →L[ℝ] Domain := potential x • (innerSL ℝ x).smulRight x

def differential (x : Domain) : Domain →L[ℝ] Domain :=
  potential x • (ContinuousLinearMap.id ℝ Domain - (2 : ℝ) • projection x)

theorem differential_apply (x v : Domain) :
    differential x v = potential x • v - (2*(potential x)^2*inner ℝ x v) • x := by
  ext k
  simp only [differential,projection,smul_apply,sub_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
    PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  ring

theorem hasFDerivAt_inversion {x : Domain} (hx : x ≠ 0) :
    HasFDerivAt inversion (differential x) x := by
  have h := (hasFDerivAt_potential hx).smul (hasFDerivAt_id (𝕜 := ℝ) x)
  have he : differential x = potential x • ContinuousLinearMap.id ℝ Domain +
      ((-2*(potential x)^2) • innerSL ℝ x).smulRight x := by
    ext v k
    simp only [differential_apply,add_apply,smul_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
      PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact h

theorem fderiv_inversion {x : Domain} (hx : x ≠ 0) :
    fderiv ℝ inversion x = potential x • (ContinuousLinearMap.id ℝ Domain - (2 : ℝ) • projection x) :=
  (hasFDerivAt_inversion hx).fderiv

theorem inversion_unit {x : Domain} (hx : ‖x‖ = 1) : inversion x = x := by
  simp only [inversion,potential,squareNorm,hx,one_pow,inv_one,one_smul]

theorem differential_unit {x : Domain} (hx : ‖x‖ = 1) (v : Domain) :
    differential x v = v - (2*inner ℝ x v) • x := by
  rw [differential_apply]
  simp only [potential,squareNorm,hx,one_pow,inv_one,one_smul,mul_one]

/-- The actual scalar value agrees across the sphere. -/
theorem value_match {u : Domain → ℝ} {x : Domain} (hx : ‖x‖ = 1) :
    u (inversion x) = u x := by rw [inversion_unit hx]

/-- Zero genuine normal derivative gives equality of the genuine full first differentials. -/
theorem fderiv_match {u : Domain → ℝ} {x : Domain} (hx : ‖x‖ = 1)
    (hu : DifferentiableAt ℝ u x) (hn : fderiv ℝ u x x = 0) :
    fderiv ℝ (u ∘ inversion) x = fderiv ℝ u x := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hu' : HasFDerivAt u (fderiv ℝ u x) (inversion x) := by
    rw [inversion_unit hx]
    exact hu.hasFDerivAt
  have h := hu'.comp x (hasFDerivAt_inversion hx0)
  rw [h.fderiv]
  ext v
  rw [ContinuousLinearMap.comp_apply,differential_unit hx,map_sub,map_smul,hn,smul_zero,sub_zero]

end
end YangMillsUniqueness.Spatial.KelvinInversionCalculus
