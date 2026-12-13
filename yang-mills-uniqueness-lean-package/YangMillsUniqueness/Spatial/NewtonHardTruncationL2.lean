import YangMillsUniqueness.Spatial.NewtonRegularizedL2Scalar
import YangMillsUniqueness.Spatial.NewtonTruncationComparison

/-!
# Uniform L2 control of the actual hard-truncated Newton Hessian

The actual hard truncation is the sum of the regularized Hessian and
its integrable error. The constructed regularized Hessian bound and
actual signed Young inequality give the uniform bound 68 pi squared
for every compact smooth scalar forcing, at every positive truncation.
-/

namespace YangMillsUniqueness.Spatial.NewtonHardTruncationL2
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare
open NewtonTruncationComparison
open scoped ENNReal Topology ContDiff Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {ε : ℝ}

theorem continuous_regularized_hessian (hε : 0 < ε) (i j : Fin 4) :
    Continuous (NewtonFundamentalSolutionRegularization.hessian ε i j) := by
  have hp := (NewtonFundamentalSolutionRegularization.contDiff_regularized hε).continuous
  unfold NewtonFundamentalSolutionRegularization.hessian
  fun_prop

theorem hardTruncation_eq (ε : ℝ) (i j : Fin 4) :
    hardTruncation ε i j = NewtonFundamentalSolutionRegularization.hessian ε i j + difference ε i j := by
  funext x
  simp only [Pi.add_apply,difference,add_sub_cancel]

theorem hardTruncation_locallyIntegrable (hε : 0 < ε) (i j : Fin 4) :
    LocallyIntegrable (hardTruncation ε i j) (volume : Measure Domain) := by
  rw [hardTruncation_eq]
  exact (continuous_regularized_hessian hε i j).locallyIntegrable.add
    (difference_integrable hε i j).locallyIntegrable

def convolution (ε : ℝ) (i j : Fin 4) (f : Domain → ℝ) : Domain → ℝ :=
  hardTruncation ε i j ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f

theorem convolution_eq (hε : 0 < ε) (f : Domain → ℝ) (hf : Continuous f)
    (hs : HasCompactSupport f) (i j : Fin 4) :
    convolution ε i j f = NewtonRegularizedL2Scalar.convolution ε i j f +
      (difference ε i j ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) := by
  unfold convolution NewtonRegularizedL2Scalar.convolution
  rw [hardTruncation_eq]
  exact (hs.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (continuous_regularized_hessian hε i j).locallyIntegrable hf).add_distrib
      (hs.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
        (difference_integrable hε i j).locallyIntegrable hf)

theorem exists_convolutionL2 (hε : 0 < ε) (f : Domain → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i j : Fin 4) :
    ∃ g : Lp ℝ 2 (volume : Measure Domain), g =ᵐ[volume] convolution ε i j f ∧
      ‖g‖ ≤ (68 * Real.pi^2) * ‖NewtonRegularizedL2Convolution.forcingL2 f hf hs‖ := by
  let a := NewtonRegularizedL2Scalar.convolutionL2 hε f hf hs i j
  let b := NewtonRegularizedL2Convolution.convolutionL2 (difference_integrable hε i j) f hf hs
  refine ⟨a+b, ?_, ?_⟩
  · rw [convolution_eq hε f hf.continuous hs i j]
    exact (Lp.coeFn_add a b).trans ((NewtonRegularizedL2Scalar.convolutionL2_ae hε f hf hs i j).add
      (NewtonRegularizedL2Convolution.convolutionL2_ae (difference_integrable hε i j) f hf hs))
  · have ha := NewtonRegularizedL2Scalar.norm_convolutionL2_le hε f hf hs i j
    have hb := NewtonRegularizedL2Convolution.norm_convolutionL2_le (difference_integrable hε i j) f hf hs
    have hbe : ‖b‖ ≤ (64 * Real.pi^2) * ‖NewtonRegularizedL2Convolution.forcingL2 f hf hs‖ :=
      hb.trans (mul_le_mul_of_nonneg_right (integral_norm_difference_le hε i j) (norm_nonneg _))
    calc
      ‖a+b‖ ≤ ‖a‖+‖b‖ := norm_add_le _ _
      _ ≤ (4 * Real.pi^2)*‖NewtonRegularizedL2Convolution.forcingL2 f hf hs‖ +
          (64 * Real.pi^2)*‖NewtonRegularizedL2Convolution.forcingL2 f hf hs‖ := add_le_add ha hbe
      _ = _ := by ring

theorem convolution_memLp_two (hε : 0 < ε) (f : Domain → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i j : Fin 4) :
    MemLp (convolution ε i j f) 2 (volume : Measure Domain) := by
  obtain ⟨g,hg,_⟩ := exists_convolutionL2 hε f hf hs i j
  exact (Lp.memLp g).ae_eq hg

def convolutionL2 (hε : 0 < ε) (f : Domain → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i j : Fin 4) :
    Lp ℝ 2 (volume : Measure Domain) := (convolution_memLp_two hε f hf hs i j).toLp _

theorem convolutionL2_ae (hε : 0 < ε) (f : Domain → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i j : Fin 4) :
    convolutionL2 hε f hf hs i j =ᵐ[volume] convolution ε i j f := MemLp.coeFn_toLp _

theorem norm_convolutionL2_le (hε : 0 < ε) (f : Domain → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (i j : Fin 4) :
    ‖convolutionL2 hε f hf hs i j‖ ≤
      (68 * Real.pi^2) * ‖NewtonRegularizedL2Convolution.forcingL2 f hf hs‖ := by
  obtain ⟨g,hg,hb⟩ := exists_convolutionL2 hε f hf hs i j
  have he : convolutionL2 hε f hf hs i j = g := Lp.ext ((convolutionL2_ae hε f hf hs i j).trans hg.symm)
  rw [he]
  exact hb

end
end YangMillsUniqueness.Spatial.NewtonHardTruncationL2
