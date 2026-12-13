import YangMillsUniqueness.Spatial.NewtonCZWeakOne
import YangMillsUniqueness.Reuse.Carleson.ToMathlib.RealInterpolation.Main

/-!
# Actual strong type three-halves for every Newton Hessian truncation

The literal integral is additive on the union of L1 and L2, since the
actual hard kernel belongs to L-infinity and L2 at each positive scale.
The proved full weak (1,1) and strong (2,2) bounds therefore satisfy every
premise of the imported Marcinkiewicz theorem. The resulting strong
three-halves bound is uniform in the positive truncation radius.
-/

namespace YangMillsUniqueness.Spatial.NewtonCZInterpolation
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment NewtonTruncationComparison NewtonCZKernel
open scoped ENNReal NNReal Topology ContDiff Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {ε : ℝ}

theorem convolution_exists (hε : 0 < ε) (i j : Fin 4) {f : Domain → ℂ}
    (hf : MemLp f 1 (volume : Measure Domain) ∨ MemLp f 2 volume) (x : Domain) :
    ConvolutionExistsAt (hardTruncation ε i j) f x (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  change Integrable (fun y => hardTruncation ε i j y • f (x-y)) volume
  rcases hf with hf | hf
  · have hm : MemLp (fun y => hardTruncation ε i j y • f (x-y)) 1 volume :=
      (NewtonCZWeakOne.hardTruncation_memLp_top hε i j).smul
        (hf.comp_measurePreserving (volume.measurePreserving_sub_left x))
    exact memLp_one_iff_integrable.mp hm
  · have hm : MemLp (fun y => hardTruncation ε i j y • f (x-y)) 1 volume :=
      (NewtonHardTruncationKernelL2.hardTruncation_memLp_two hε i j).smul
        (hf.comp_measurePreserving (volume.measurePreserving_sub_left x))
    exact memLp_one_iff_integrable.mp hm

theorem subadditive_one_two (hε : 0 < ε) (i j : Fin 4) :
    AESubadditiveOn (czOperator (complexKernel i j) ε)
      (fun f => MemLp f 1 (volume : Measure Domain) ∨ MemLp f 2 volume) 1 volume := by
  intro f g hf hg
  apply Eventually.of_forall
  intro x
  rw [← NewtonCZOperator.convolution_eq_czOperator ε i j (f+g),
    ← NewtonCZOperator.convolution_eq_czOperator ε i j f,
    ← NewtonCZOperator.convolution_eq_czOperator ε i j g]
  change ‖(hardTruncation ε i j ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] (f+g)) x‖ₑ ≤ _
  rw [(convolution_exists hε i j hf x).distrib_add (convolution_exists hε i j hg x),one_mul]
  exact enorm_add_le _ _

def constant : ℝ≥0 := C_realInterpolation 1 2 1 2 (3/2) (C10_0_3 4) (C_Ts 4) 1 (2/3)

private theorem theta_lt_one : (2/3 : ℝ≥0∞) < 1 := by
  apply (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
  norm_num

private theorem exponent_relation : (3/2 : ℝ≥0∞)⁻¹ = (1-2/3)/1+(2/3)/2 := by
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.inv_ne_top.mpr
    (ENNReal.div_ne_zero.mpr ⟨by norm_num,by norm_num⟩)) (by finiteness)).mp
  rw [ENNReal.toReal_inv,ENNReal.toReal_div,ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_div,ENNReal.toReal_div,ENNReal.toReal_sub_of_le theta_lt_one.le]
  all_goals norm_num [ENNReal.toReal_div]

theorem constant_pos : 0 < constant := by
  apply C_realInterpolation_pos (by norm_num : 0 < (1 : ℝ≥0))
    (by norm_num : (1 : ℝ≥0∞) ∈ Ioc 0 1) (by norm_num : (2 : ℝ≥0∞) ∈ Ioc 0 2)
    (by norm_num : (1 : ℝ≥0∞) ≠ 2) ⟨ENNReal.div_pos (by norm_num) (by norm_num),theta_lt_one⟩
  · rw [C10_0_3_def]
    positivity
  · unfold C_Ts
    positivity
  · exact exponent_relation

/-- Uniform full strong `(3/2,3/2)` for the literal Newton truncation. -/
theorem strong_three_halves (hε : 0 < ε) (i j : Fin 4) :
    HasStrongType (czOperator (complexKernel i j) ε) (3/2) (3/2) volume volume constant := by
  apply exists_hasStrongType_real_interpolation
    (p₀ := 1) (p₁ := 2) (q₀ := 1) (q₁ := 2) (t := 2/3) (A := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨ENNReal.div_pos (by norm_num) (by norm_num),theta_lt_one⟩
  · rw [C10_0_3_def]
    positivity
  · unfold C_Ts
    positivity
  · exact exponent_relation
  · exact exponent_relation
  · intro f hf
    exact czOperator_aestronglyMeasurable hf.aestronglyMeasurable
  · exact subadditive_one_two hε i j
  · exact NewtonCZWeakOne.weak_one hε i j
  · exact HasStrongType.hasWeakType (by norm_num) (NewtonCZOperator.strong_two hε i j)

theorem convolution_memLp_three_halves (hε : 0 < ε) (i j : Fin 4)
    {f : Domain → ℂ} (hf : MemLp f (3/2) (volume : Measure Domain)) :
    MemLp (NewtonHardTruncationL2Complex.convolution ε i j f) (3/2) volume := by
  rw [NewtonCZOperator.convolution_eq_czOperator]
  have h := strong_three_halves hε i j f hf
  exact h.2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)

theorem convolution_eLpNorm_le (hε : 0 < ε) (i j : Fin 4)
    {f : Domain → ℂ} (hf : MemLp f (3/2) (volume : Measure Domain)) :
    eLpNorm (NewtonHardTruncationL2Complex.convolution ε i j f) (3/2) volume ≤
      constant*eLpNorm f (3/2) volume := by
  rw [NewtonCZOperator.convolution_eq_czOperator]
  exact (strong_three_halves hε i j f hf).2

end
end YangMillsUniqueness.Spatial.NewtonCZInterpolation
