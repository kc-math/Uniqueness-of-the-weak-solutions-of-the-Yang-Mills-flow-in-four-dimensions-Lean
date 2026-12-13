import YangMillsUniqueness.Geometry.NormalizedChartMetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue

/-! An actual sphere-fixing collar map. Its boundary differential changes
only the transverse direction. Smallness of the derivative of its actual
correction constructs a global homeomorphism, rather than postulating a
coordinate inverse. The coefficient smallness needed by this construction
is explicit here; its realization for every final metric is separate. -/

namespace YangMillsUniqueness.Geometry.RadialBoundaryCollar
noncomputable section
open Set Metric Spatial.WeakCoulombAlignment
open scoped ContDiff Topology NNReal
set_option maxHeartbeats 1800000

def defining (y : Domain) : ℝ := (‖y‖^2-1)/2
def correction (v : Domain → Domain) (y : Domain) : Domain := defining y • v y
def map (v : Domain → Domain) (y : Domain) : Domain := y+correction v y

theorem defining_smooth : ContDiff ℝ (⊤ : ℕ∞) defining :=
  ((contDiff_id.norm_sq ℝ).sub contDiff_const).div_const 2

theorem correction_smooth {v : Domain → Domain} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (correction v) := defining_smooth.smul hv

theorem map_smooth {v : Domain → Domain} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (map v) := contDiff_id.add (correction_smooth hv)

theorem defining_zero {y : Domain} (hy : ‖y‖=1) : defining y=0 := by simp [defining,hy]

theorem map_sphere (v : Domain → Domain) {y : Domain} (hy : ‖y‖=1) : map v y=y := by
  simp [map,correction,defining_zero hy]

theorem map_zero {v : Domain → Domain} (hv : v 0=0) : map v 0=0 := by
  simp [map,correction,hv]

theorem hasFDerivAt_defining (y : Domain) : HasFDerivAt defining (innerSL ℝ y) y := by
  have h := (((hasFDerivAt_id (𝕜 := ℝ) y).norm_sq).sub_const 1).const_smul (1/2 : ℝ)
  convert h using 1
  · funext w
    simp only [defining,Pi.smul_apply,smul_eq_mul,id_eq]
    ring
  · ext w
    simp

def boundaryDerivative (v y : Domain) : Domain →L[ℝ] Domain :=
  ContinuousLinearMap.id ℝ Domain+(innerSL ℝ y).smulRight v

theorem boundaryDerivative_apply (v y w : Domain) :
    boundaryDerivative v y w = w+inner ℝ y w • v := rfl

theorem hasFDerivAt_map_boundary {v : Domain → Domain} {y : Domain}
    (hv : DifferentiableAt ℝ v y) (hy : ‖y‖=1) :
    HasFDerivAt (map v) (boundaryDerivative (v y) y) y := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) y).add
    ((hasFDerivAt_defining y).smul hv.hasFDerivAt)
  convert h using 1
  · rfl
  · simp only [boundaryDerivative, defining_zero hy, zero_smul, zero_add]

theorem fderiv_map_boundary {v : Domain → Domain} {y : Domain}
    (hv : DifferentiableAt ℝ v y) (hy : ‖y‖=1) :
    fderiv ℝ (map v) y=boundaryDerivative (v y) y := (hasFDerivAt_map_boundary hv hy).fderiv

theorem boundary_tangent_fixed (v y w : Domain) (hw : inner ℝ y w=0) :
    boundaryDerivative v y w=w := by simp [boundaryDerivative_apply,hw]

theorem boundary_normal {v y : Domain} (hy : ‖y‖=1) :
    boundaryDerivative (v-y) y y=v := by
  rw [boundaryDerivative_apply,real_inner_self_eq_norm_sq,hy]
  simp

theorem approximation {v : Domain → Domain} (hv : Differentiable ℝ (correction v))
    (hc : ∀ x, ‖fderiv ℝ (correction v) x‖₊ ≤ (1/2 : ℝ≥0)) :
    ApproximatesLinearOn (map v) (ContinuousLinearEquiv.refl ℝ Domain).toContinuousLinearMap
      univ (1/2 : ℝ≥0) := by
  have hl := lipschitzWith_of_nnnorm_fderiv_le hv hc
  have he : (fun x => map v x-(ContinuousLinearEquiv.refl ℝ Domain) x)=correction v := by
    funext x
    simp [map]
  exact (he ▸ hl).lipschitzOnWith.approximatesLinearOn

def homeomorph {v : Domain → Domain} (hv : Differentiable ℝ (correction v))
    (hc : ∀ x, ‖fderiv ℝ (correction v) x‖₊ ≤ (1/2 : ℝ≥0)) : Domain ≃ₜ Domain :=
  (approximation hv hc).toHomeomorph (map v) (Or.inr (by norm_num))

theorem homeomorph_apply {v : Domain → Domain} (hv : Differentiable ℝ (correction v))
    (hc : ∀ x, ‖fderiv ℝ (correction v) x‖₊ ≤ (1/2 : ℝ≥0)) (y : Domain) :
    homeomorph hv hc y=map v y := rfl

end
end YangMillsUniqueness.Geometry.RadialBoundaryCollar
