import YangMillsUniqueness.Spatial.NewtonCZThree
import YangMillsUniqueness.Spatial.SignedKernelYoungThree

/-!
# Uniform cubic control of the actual regularized Newton Hessians

The literal regularized Hessian convolution is the hard truncation minus
its actual signed integrable difference. The proved strong L3 estimate
and signed Young bound give an epsilon-independent L3 estimate.
-/

namespace YangMillsUniqueness.Spatial.NewtonRegularizedThree
noncomputable section
open MeasureTheory Geometry Set Metric Filter Function
open WeakCoulombAlignment NewtonTruncationComparison
open scoped ENNReal NNReal Topology ContDiff Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
variable {ε : ℝ}

def constant : ℝ := (NewtonCZInterpolation.constant : ℝ)+64*Real.pi^2

theorem constant_nonneg : 0 ≤ constant := by unfold constant; positivity

theorem convolution_eq (hε : 0 < ε) (f : Domain → ℝ) (hf : Continuous f)
    (hs : HasCompactSupport f) (i j : Fin 4) :
    NewtonRegularizedL2Scalar.convolution ε i j f = NewtonHardTruncationL2.convolution ε i j f -
      SignedKernelYoungThree.convolution (difference ε i j) f := by
  have he := NewtonHardTruncationL2.convolution_eq hε f hf hs i j
  funext x
  have hx := congrFun he x
  change NewtonRegularizedL2Scalar.convolution ε i j f x =
    NewtonHardTruncationL2.convolution ε i j f x - SignedKernelYoungThree.convolution (difference ε i j) f x
  change NewtonHardTruncationL2.convolution ε i j f x =
    NewtonRegularizedL2Scalar.convolution ε i j f x + SignedKernelYoungThree.convolution (difference ε i j) f x at hx
  exact eq_sub_iff_add_eq.mpr hx.symm

theorem convolution_memLp_three (hε : 0 < ε) (f : Domain → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i j : Fin 4) :
    MemLp (NewtonRegularizedL2Scalar.convolution ε i j f) 3 (volume : Measure Domain) := by
  rw [convolution_eq hε f hf.continuous hs i j]
  have hf3 : MemLp f 3 volume := hf.continuous.memLp_of_hasCompactSupport hs
  have hh := NewtonCZThree.real_strong_three hε i j f hf3
  have hm : MemLp (NewtonHardTruncationL2.convolution ε i j f) 3 volume :=
    hh.2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf3)
  exact hm.sub (SignedKernelYoungThree.convolution_memLp_three (difference_integrable hε i j) f hf hs)

theorem eLpNorm_convolution_le (hε : 0 < ε) (f : Domain → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i j : Fin 4) :
    eLpNorm (NewtonRegularizedL2Scalar.convolution ε i j f) 3 volume ≤
      ENNReal.ofReal constant*eLpNorm f 3 volume := by
  have hf3 : MemLp f 3 volume := hf.continuous.memLp_of_hasCompactSupport hs
  have hh := NewtonCZThree.real_strong_three hε i j f hf3
  have hd := SignedKernelYoungThree.convolution_memLp_three (difference_integrable hε i j) f hf hs
  rw [convolution_eq hε f hf.continuous hs i j]
  calc
    _ ≤ eLpNorm (NewtonHardTruncationL2.convolution ε i j f) 3 volume +
        eLpNorm (SignedKernelYoungThree.convolution (difference ε i j) f) 3 volume :=
      eLpNorm_sub_le (by norm_num)
    _ ≤ NewtonCZInterpolation.constant*eLpNorm f 3 volume +
        ENNReal.ofReal (64*Real.pi^2)*eLpNorm f 3 volume := add_le_add hh.2
      ((SignedKernelYoungThree.eLpNorm_convolution_le (difference_integrable hε i j) f hf hs).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (integral_norm_difference_le hε i j)) _))
    _ = _ := by
      rw [← add_mul,constant,ENNReal.ofReal_add (NNReal.coe_nonneg _) (by positivity),ENNReal.ofReal_coe_nnreal]

end
end YangMillsUniqueness.Spatial.NewtonRegularizedThree
