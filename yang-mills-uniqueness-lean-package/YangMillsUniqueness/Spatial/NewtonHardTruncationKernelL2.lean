import YangMillsUniqueness.Spatial.NewtonHardTruncationL2

/-!
# Actual L2 integrability of every positive hard truncation

The square of the hard-truncated Hessian is dominated by the already
constructed integrable regularized source. This fixed-scale L2 fact
makes convolution point evaluation continuous in the L2 forcing.
-/

namespace YangMillsUniqueness.Spatial.NewtonHardTruncationKernelL2
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment FourDimensionalNewtonKernel
open NewtonTruncationComparison NewtonFundamentalSolutionRegularization
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {ε : ℝ}

theorem norm_hardTruncation_le (hε : 0 < ε) (i j : Fin 4) (x : Domain) :
    ‖hardTruncation ε i j x‖ ≤ 40 * (regularized ε x)^2 := by
  have hr := regularized_nonneg ε x
  unfold hardTruncation
  split_ifs with hx
  · have hn : x ≠ 0 := norm_pos_iff.mp (hε.trans hx)
    have hs := squareNorm_pos hn
    have hp : 0 ≤ potential x := inv_nonneg.mpr hs.le
    have hden := denominator_pos hε x
    have hsq : ε^2 ≤ squareNorm x := by unfold squareNorm; nlinarith
    have hb : potential x ≤ 2 * regularized ε x := by
      change (squareNorm x)⁻¹ ≤ 2*(denominator ε x)⁻¹
      rw [← div_eq_mul_inv,le_div_iff₀ hden]
      calc
        _ ≤ (squareNorm x)⁻¹ * (2*squareNorm x) :=
          mul_le_mul_of_nonneg_left (by unfold denominator; linarith) (inv_nonneg.mpr hs.le)
        _ = 2 := by field_simp
    exact (FourDimensionalNewtonKernel.norm_hessian_le i j hn).trans (by nlinarith [sq_nonneg (2*regularized ε x-potential x)])
  · simp only [norm_zero]
    positivity

theorem norm_hardTruncation_sq_le_source (hε : 0 < ε) (i j : Fin 4) (x : Domain) :
    ‖hardTruncation ε i j x‖^2 ≤ 200 * source ε x / ε^4 := by
  have hr := regularized_nonneg ε x
  have hden : denominator ε x * regularized ε x = 1 :=
    mul_inv_cancel₀ (denominator_pos hε x).ne'
  have hmul : ε^2 * regularized ε x ≤ 1 := by
    calc
      _ ≤ denominator ε x * regularized ε x :=
        mul_le_mul_of_nonneg_right (by unfold denominator squareNorm; exact le_add_of_nonneg_right (sq_nonneg _)) hr
      _ = _ := hden
  have hp : ε^2 * (regularized ε x)^4 ≤ (regularized ε x)^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hmul (pow_nonneg hr 3)]
  have hb := pow_le_pow_left₀ (norm_nonneg _) (norm_hardTruncation_le hε i j x) 2
  calc
    _ ≤ 1600*(regularized ε x)^4 := by nlinarith [hb]
    _ ≤ _ := by
      rw [le_div_iff₀ (pow_pos hε 4)]
      unfold source
      have ht := mul_le_mul_of_nonneg_left hp (sq_nonneg ε)
      nlinarith

theorem hardTruncation_measurable (hε : 0 < ε) (i j : Fin 4) :
    Measurable (hardTruncation ε i j) := by
  rw [NewtonHardTruncationL2.hardTruncation_eq]
  exact (NewtonHardTruncationL2.continuous_regularized_hessian hε i j).measurable.add
    (difference_measurable ε i j)

theorem hardTruncation_memLp_two (hε : 0 < ε) (i j : Fin 4) :
    MemLp (hardTruncation ε i j) 2 (volume : Measure Domain) := by
  apply (memLp_two_iff_integrable_sq_norm (hardTruncation_measurable hε i j).aestronglyMeasurable).mpr
  apply ((NewtonFundamentalSolutionMass.source_integrable hε).const_mul 200 |>.div_const (ε^4)).mono'
    ((hardTruncation_measurable hε i j).aestronglyMeasurable.norm.pow 2)
  exact Eventually.of_forall fun x => by
    simpa only [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)] using norm_hardTruncation_sq_le_source hε i j x

def kernelL2 (hε : 0 < ε) (i j : Fin 4) : Lp ℝ 2 (volume : Measure Domain) :=
  (hardTruncation_memLp_two hε i j).toLp _

theorem kernelL2_ae (hε : 0 < ε) (i j : Fin 4) :
    kernelL2 hε i j =ᵐ[volume] hardTruncation ε i j := MemLp.coeFn_toLp _

end
end YangMillsUniqueness.Spatial.NewtonHardTruncationKernelL2
