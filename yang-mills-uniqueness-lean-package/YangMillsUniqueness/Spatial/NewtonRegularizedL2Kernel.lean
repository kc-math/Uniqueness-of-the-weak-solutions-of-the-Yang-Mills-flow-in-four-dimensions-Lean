import YangMillsUniqueness.Spatial.NewtonFundamentalSolutionMass
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Genuine L2 first derivatives of the regularized Newton potential

The pointwise squared derivative is bounded by the actual integrable
source divided by `2 epsilon^2`. Thus its global L2 class is constructed
without assuming global L2 integrability of the potential itself.
-/

namespace YangMillsUniqueness.Spatial.NewtonRegularizedL2Kernel
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment FourDimensionalNewtonKernel
open NewtonFundamentalSolutionRegularization NewtonFundamentalSolutionMass
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem norm_first_sq_le {ε : ℝ} (hε : 0 < ε) (i : Fin 4) (x : Domain) :
    ‖NewtonFundamentalSolutionRegularization.first ε i x‖^2 ≤ source ε x/(2*ε^2) := by
  have hp := regularized_nonneg ε x
  have hcoord : (x i)^2 ≤ denominator ε x := by
    have hc := norm_coordinate_le x i
    have hh := pow_le_pow_left₀ (norm_nonneg (x i)) hc 2
    simp only [Real.norm_eq_abs,sq_abs] at hh
    unfold denominator squareNorm
    nlinarith [sq_nonneg ε]
  have hi : denominator ε x*(regularized ε x)^4 = (regularized ε x)^3 := by
    unfold regularized
    field_simp
  calc
    _ = 4*(x i)^2*(regularized ε x)^4 := by
      simp only [NewtonFundamentalSolutionRegularization.first,Real.norm_eq_abs,sq_abs]
      ring
    _ ≤ 4*denominator ε x*(regularized ε x)^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoord (by norm_num)) (pow_nonneg hp _)
    _ = _ := by
      rw [mul_assoc,hi]
      unfold source
      field_simp
      ring

theorem continuous_first {ε : ℝ} (hε : 0 < ε) (i : Fin 4) :
    Continuous (NewtonFundamentalSolutionRegularization.first ε i) :=
  continuous_iff_continuousAt.mpr fun x => (hasFDerivAt_first hε i x).continuousAt

theorem first_memLp_two {ε : ℝ} (hε : 0 < ε) (i : Fin 4) :
    MemLp (NewtonFundamentalSolutionRegularization.first ε i) 2 (volume : Measure Domain) := by
  apply (memLp_two_iff_integrable_sq_norm (continuous_first hε i).aestronglyMeasurable).mpr
  apply ((source_integrable hε).div_const (2*ε^2)).mono'
    ((continuous_first hε i).norm.pow 2).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    simpa only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] using norm_first_sq_le hε i x

def firstL2 {ε : ℝ} (hε : 0 < ε) (i : Fin 4) : Lp ℝ 2 (volume : Measure Domain) :=
  (first_memLp_two hε i).toLp (NewtonFundamentalSolutionRegularization.first ε i)

theorem firstL2_ae {ε : ℝ} (hε : 0 < ε) (i : Fin 4) :
    firstL2 hε i =ᵐ[volume] NewtonFundamentalSolutionRegularization.first ε i := MemLp.coeFn_toLp _

end
end YangMillsUniqueness.Spatial.NewtonRegularizedL2Kernel
