import YangMillsUniqueness.Geometry.RadialBoundaryCollar
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue

/-! The actual collar homeomorphism has a smooth inverse and preserves
the unit ball, once its actual derivative defect is bounded by one half.
The smallness condition is an explicit quantitative condition on a real
function, not a supplied inverse or a boundary regularity contract. -/

namespace YangMillsUniqueness.Geometry.RadialBoundaryDiffeomorphism
noncomputable section
open Set Metric Spatial.WeakCoulombAlignment RadialBoundaryCollar
open scoped ContDiff Topology NNReal
set_option maxHeartbeats 2400000

variable {v : Domain → Domain} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
  (hc : ∀ x, ‖fderiv ℝ (correction v) x‖₊ ≤ (1/2 : ℝ≥0))

include hc in
theorem norm_derivative_lt_one (x : Domain) : ‖fderiv ℝ (correction v) x‖ < 1 := by
  have h : ‖fderiv ℝ (correction v) x‖ ≤ (1/2 : ℝ) := by exact_mod_cast hc x
  linarith

def derivativeEquiv (x : Domain) : Domain ≃L[ℝ] Domain :=
  ContinuousLinearEquiv.ofUnit (Units.oneSub (-fderiv ℝ (correction v) x)
    (by rw [norm_neg]; exact norm_derivative_lt_one hc x))

theorem derivativeEquiv_apply (x w : Domain) :
    derivativeEquiv hc x w = w+fderiv ℝ (correction v) x w := by
  change w-(-fderiv ℝ (correction v) x w)=_
  exact sub_neg_eq_add _ _

include hv in
theorem hasFDerivAt_equiv (x : Domain) :
    HasFDerivAt (map v) (derivativeEquiv hc x).toContinuousLinearMap x := by
  convert (hasFDerivAt_id (𝕜 := ℝ) x).add
    ((correction_smooth hv).differentiable (by norm_num) x).hasFDerivAt using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro w
    exact derivativeEquiv_apply hc x w

theorem inverse_smooth :
    ContDiff ℝ (⊤ : ℕ∞)
      (homeomorph ((correction_smooth hv).differentiable (by norm_num)) hc).symm :=
  Homeomorph.contDiff_symm _ (hasFDerivAt_equiv hv hc) (map_smooth hv)

theorem mapsTo_ball_of_sphere_fixed {f : Domain → Domain} (hf : Continuous f)
    (hi : Function.Injective f) (h0 : f 0=0)
    (hs : ∀ y, ‖y‖=1 → f y=y) : MapsTo f (ball 0 1) (ball 0 1) := by
  intro x hx
  have hxn : ‖x‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hx
  change dist (f x) 0 < 1
  rw [dist_zero_right]
  by_contra hn
  have hc : Continuous (fun t : ℝ => ‖f (t • x)‖) := (hf.comp (continuous_id.smul continuous_const)).norm
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc.continuousOn
    (show (1 : ℝ) ∈ Icc (‖f ((0 : ℝ) • x)‖) (‖f ((1 : ℝ) • x)‖) by
      simp only [zero_smul,one_smul,h0,norm_zero]
      exact ⟨by norm_num,le_of_not_gt hn⟩)
  change ‖f (t • x)‖=1 at he
  have hfix := hs (f (t • x)) he
  have htx : t • x=f (t • x) := hi hfix.symm
  have htlt : ‖t • x‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt hxn
  rw [htx,he] at htlt
  exact lt_irrefl _ htlt

theorem homeomorph_ball (h0 : v 0=0) :
    (homeomorph ((correction_smooth hv).differentiable (by norm_num)) hc) '' ball 0 1=ball 0 1 := by
  let H := homeomorph ((correction_smooth hv).differentiable (by norm_num)) hc
  have hH0 : H 0=0 := map_zero h0
  have hHs : ∀ y, ‖y‖=1 → H y=y := fun _y hy => map_sphere v hy
  have hHi0 : H.symm 0=0 := by
    apply H.injective
    rw [H.apply_symm_apply,hH0]
  have hHis : ∀ y, ‖y‖=1 → H.symm y=y := by
    intro y hy
    apply H.injective
    rw [H.apply_symm_apply,hHs y hy]
  apply Subset.antisymm
  · exact (mapsTo_ball_of_sphere_fixed H.continuous H.injective hH0 hHs).image_subset
  · intro y hy
    exact ⟨H.symm y,mapsTo_ball_of_sphere_fixed H.symm.continuous H.symm.injective hHi0 hHis hy,
      H.apply_symm_apply y⟩

end
end YangMillsUniqueness.Geometry.RadialBoundaryDiffeomorphism
