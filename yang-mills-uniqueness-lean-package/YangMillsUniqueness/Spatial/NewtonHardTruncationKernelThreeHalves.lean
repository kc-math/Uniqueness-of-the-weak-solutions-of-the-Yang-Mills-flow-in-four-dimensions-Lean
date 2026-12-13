import YangMillsUniqueness.Spatial.NewtonHardTruncationKernelL2

/-!
# Actual three-halves integrability of a positive Newton truncation

The three-halves power of the actual kernel is dominated by the proved
integrable regularized source. Consequently convolution point evaluation
is available for arbitrary L3 forcing by the genuine Holder pairing.
-/

namespace YangMillsUniqueness.Spatial.NewtonHardTruncationKernelThreeHalves
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment NewtonTruncationComparison NewtonFundamentalSolutionRegularization
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ (3/2)) := ⟨by
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
  norm_num⟩
variable {ε : ℝ}

theorem norm_rpow_le_source (hε : 0 < ε) (i j : Fin 4) (x : Domain) :
    ‖hardTruncation ε i j x‖^(3/2 : ℝ) ≤
      ((40 : ℝ)^(3/2 : ℝ)/(8*ε^2))*source ε x := by
  have hr := regularized_nonneg ε x
  have hb := Real.rpow_le_rpow (norm_nonneg _) (NewtonHardTruncationKernelL2.norm_hardTruncation_le hε i j x)
    (by norm_num : 0 ≤ (3/2 : ℝ))
  have he : ((regularized ε x)^2)^(3/2 : ℝ) = (regularized ε x)^3 := by
    rw [← Real.rpow_natCast (regularized ε x) 2,← Real.rpow_mul hr]
    norm_num
  rw [Real.mul_rpow (by norm_num) (sq_nonneg _),he] at hb
  exact hb.trans_eq (by unfold source; field_simp [hε.ne'])

theorem hardTruncation_memLp_three_halves (hε : 0 < ε) (i j : Fin 4) :
    MemLp (hardTruncation ε i j) (3/2) (volume : Measure Domain) := by
  have hm : AEStronglyMeasurable (hardTruncation ε i j) (volume : Measure Domain) :=
    (NewtonHardTruncationKernelL2.hardTruncation_measurable hε i j).aestronglyMeasurable
  apply (integrable_norm_rpow_iff hm (ENNReal.div_ne_zero.mpr ⟨by norm_num,by norm_num⟩) (by finiteness)).mp
  rw [ENNReal.toReal_div]
  norm_num only [ENNReal.toReal_ofNat]
  apply ((NewtonFundamentalSolutionMass.source_integrable hε).const_mul
    ((40 : ℝ)^(3/2 : ℝ)/(8*ε^2))).mono' (hm.norm.aemeasurable.pow_const _).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact norm_rpow_le_source hε i j x

def kernelThreeHalves (hε : 0 < ε) (i j : Fin 4) : Lp ℝ (3/2) (volume : Measure Domain) :=
  (hardTruncation_memLp_three_halves hε i j).toLp _

theorem kernelThreeHalves_ae (hε : 0 < ε) (i j : Fin 4) :
    kernelThreeHalves hε i j =ᵐ[volume] hardTruncation ε i j := MemLp.coeFn_toLp _

end
end YangMillsUniqueness.Spatial.NewtonHardTruncationKernelThreeHalves
