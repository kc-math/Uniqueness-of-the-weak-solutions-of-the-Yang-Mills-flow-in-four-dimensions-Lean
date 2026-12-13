import YangMillsUniqueness.Spatial.BallSubcriticalSobolevMollification

/-!
# Actual scalar L3 contraction of normalized smooth convolution

The genuine Bochner average of the translation orbit represents the
pointwise convolution of the original L3 function. Faithful Lp
representatives therefore give the actual eLpNorm contraction, without
an assumed pointwise convolution estimate.
-/

namespace YangMillsUniqueness.Spatial.ScalarMollifierThree
noncomputable section
open MeasureTheory Geometry Filter Set
open WeakCoulombAlignment BallSubcriticalSobolevMollification
open scoped ENNReal Topology Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

theorem convolution_eLpNorm_le (φ : ContDiffBump (0 : Domain))
    {f : Domain → ℝ} (hf : MemLp f 3 (volume : Measure Domain)) :
    eLpNorm (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) 3 volume ≤
      eLpNorm f 3 volume := by
  let q : Lp ℝ 3 (volume : Measure Domain) := hf.toLp f
  have hb := ENNReal.ofReal_le_ofReal (norm_average_le φ q)
  rw [ofReal_norm,ofReal_norm,Lp.enorm_def,Lp.enorm_def,
    eLpNorm_congr_ae (average_ae_pointwise φ q)] at hb
  have hq : q =ᵐ[volume] f := hf.coeFn_toLp
  rw [convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _) hq,
    eLpNorm_congr_ae hq] at hb
  exact hb

theorem convolution_memLp_three (φ : ContDiffBump (0 : Domain))
    {f : Domain → ℝ} (hf : MemLp f 3 (volume : Measure Domain)) :
    MemLp (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) 3 volume := by
  let q : Lp ℝ 3 (volume : Measure Domain) := hf.toLp f
  have hm := pointwise_memLp φ q
  rw [convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _) hf.coeFn_toLp] at hm
  exact hm

end
end YangMillsUniqueness.Spatial.ScalarMollifierThree
