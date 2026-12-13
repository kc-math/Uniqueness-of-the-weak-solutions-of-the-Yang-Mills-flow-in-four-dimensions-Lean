import YangMillsUniqueness.Analysis.BoundedAlgebraImage
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# A local logarithm for the actual bounded-product exponential

The exponential transported through the proved Banach-algebra equivalence
has strict derivative equal to the identity at zero. The Banach inverse
function theorem constructs genuine open neighborhoods and a two-sided
local inverse. This is an ambient algebra statement, not a gauge-fixing
or elliptic inverse assertion.
-/

namespace YangMillsUniqueness.BoundedAlgebraImage
noncomputable section
open scoped Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (d : Product V)

theorem exponential_strict_zero : HasStrictFDerivAt (exponential d) (ContinuousLinearMap.id ℝ V) 0 := by
  have he : HasStrictFDerivAt (NormedSpace.exp : algebra d → algebra d)
      (1 : algebra d →L[ℝ] algebra d) (toAlgebra d 0) := by
    simpa only [map_zero] using (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := algebra d))
  have ht : HasStrictFDerivAt (toAlgebra d) (toAlgebra d) (0 : V) := (toAlgebra d).hasStrictFDerivAt
  have hc := he.comp (0 : V) ht
  have hf : HasStrictFDerivAt (fromAlgebra d) (fromAlgebra d)
      (NormedSpace.exp (toAlgebra d (0 : V))) := (fromAlgebra d).hasStrictFDerivAt
  have hh := hf.comp (0 : V) hc
  convert hh using 1
  · rfl
  · ext x
    simp only [ContinuousLinearMap.comp_apply,one_apply_eq_self,ContinuousLinearMap.id_apply,from_to]

def chart : OpenPartialHomeomorph V V :=
  (exponential_strict_zero d).toOpenPartialHomeomorph (f' := ContinuousLinearEquiv.refl ℝ V) (exponential d)

@[simp] theorem chart_apply (x : V) : chart d x = exponential d x := rfl

theorem zero_mem_source : (0 : V) ∈ (chart d).source :=
  (exponential_strict_zero d).mem_toOpenPartialHomeomorph_source (f' := ContinuousLinearEquiv.refl ℝ V)

theorem unit_mem_target : d.unit ∈ (chart d).target := by
  unfold chart
  simpa only [exponential_zero] using (exponential_strict_zero d).image_mem_toOpenPartialHomeomorph_target
    (f' := ContinuousLinearEquiv.refl ℝ V)

def localLog : V → V := (chart d).symm

theorem localLog_exponential {x : V} (hx : x ∈ (chart d).source) :
    localLog d (exponential d x) = x := (chart d).left_inv hx

theorem exponential_localLog {y : V} (hy : y ∈ (chart d).target) :
    exponential d (localLog d y) = y := (chart d).right_inv hy

@[simp] theorem localLog_unit : localLog d d.unit = 0 := by
  have h := localLog_exponential d (zero_mem_source d)
  simpa only [exponential_zero] using h

theorem localLog_strict_unit : HasStrictFDerivAt (localLog d) (ContinuousLinearMap.id ℝ V) d.unit := by
  unfold localLog chart
  simpa only [HasStrictFDerivAt.localInverse,exponential_zero,ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.coe_refl] using (exponential_strict_zero d).to_localInverse
    (f' := ContinuousLinearEquiv.refl ℝ V)

theorem localLog_analytic_unit : AnalyticAt ℝ (localLog d) d.unit := by
  unfold localLog
  have h := (chart d).analyticAt_symm' (i := ContinuousLinearEquiv.refl ℝ V)
    (zero_mem_source d) (exponential_analytic d 0) (exponential_strict_zero d).hasFDerivAt.fderiv
  simpa only [chart_apply,exponential_zero] using h

theorem localLog_contDiffAt_unit (n : WithTop ℕ∞) : ContDiffAt ℝ n (localLog d) d.unit :=
  (localLog_analytic_unit d).contDiffAt

end
end YangMillsUniqueness.BoundedAlgebraImage
