import YangMillsUniqueness.Spatial.BallPoincare
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Actual Young L1-by-L2 control for compact smooth forcing

The scalar kernel is any signed integrable function. Weighted Cauchy--
Schwarz with the actual finite measure `|kernel| dx`, followed by Fubini,
proves global L2 control of the literal convolution. No convolution norm
or kernel boundedness is assumed.
-/

namespace YangMillsUniqueness.Spatial.NewtonRegularizedL2Convolution
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare
open scoped ENNReal Topology Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def weight (κ : Domain → ℝ) : Measure Domain :=
  volume.withDensity (fun y => (‖κ y‖₊ : ℝ≥0∞))

theorem finite_weight {κ : Domain → ℝ} (hκ : Integrable κ volume) : IsFiniteMeasure (weight κ) := by
  apply isFiniteMeasure_withDensity
  exact hκ.hasFiniteIntegral.ne

theorem integral_weight {κ : Domain → ℝ} (hκ : Integrable κ volume) (g : Domain → V) :
    (∫ y, g y ∂weight κ) = ∫ y, ‖κ y‖ • g y := by
  rw [weight,integral_withDensity_eq_integral_smul₀ hκ.aestronglyMeasurable.nnnorm.aemeasurable]
  rfl

theorem weight_mass {κ : Domain → ℝ} (hκ : Integrable κ volume) :
    (weight κ).real univ = ∫ y, ‖κ y‖ := by
  have h := integral_weight (V := ℝ) hκ (fun _ => 1)
  simpa only [integral_const,smul_eq_mul,mul_one] using h

theorem pointwise_norm_sq_le {κ : Domain → ℝ} (hκ : Integrable κ volume)
    (f : Domain → V) (hf : Continuous f) (hs : HasCompactSupport f) (x : Domain) :
    ‖(κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x‖^2 ≤
      (∫ y, ‖κ y‖) * ∫ y, ‖κ y‖ * ‖f (x-y)‖^2 := by
  letI : IsFiniteMeasure (weight κ) := finite_weight hκ
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hf
  have hm : MemLp (fun y => f (x-y)) 2 (weight κ) :=
    MemLp.of_bound (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable M
      (Eventually.of_forall fun y => hM (x-y))
  have hc := BallPoincare.sq_integral_norm_le hm
  rw [weight_mass hκ,integral_weight hκ,integral_weight hκ] at hc
  simp only [smul_eq_mul] at hc
  have hb := norm_integral_le_integral_norm (μ := (volume : Measure Domain)) (fun y => κ y • f (x-y))
  simp only [norm_smul] at hb
  have hb2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  change ‖(κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x‖^2 ≤ _ at hb2
  exact hb2.trans hc

theorem square_convolution_integrable {κ : Domain → ℝ} (hκ : Integrable κ volume)
    (f : Domain → V) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    Integrable (fun x => ‖(κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x‖^2) volume := by
  have hf2 : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hs
  have hij := hκ.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
    (hf2.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
  have hi : Integrable (fun x => ∫ y, ‖κ y‖*‖f (x-y)‖^2) volume := hij.integral_prod_left
  have hc : Continuous (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) :=
    (hs.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hκ.locallyIntegrable hf).continuous
  apply (hi.const_mul (∫ y, ‖κ y‖)).mono' (hc.norm.pow 2).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    simpa only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] using pointwise_norm_sq_le hκ f hf.continuous hs x

theorem convolution_memLp_two {κ : Domain → ℝ} (hκ : Integrable κ volume)
    (f : Domain → V) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    MemLp (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) 2 volume := by
  have hc := hs.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hκ.locallyIntegrable hf
  exact (memLp_two_iff_integrable_sq_norm hc.continuous.aestronglyMeasurable).mpr
    (square_convolution_integrable hκ f hf hs)

def convolutionL2 {κ : Domain → ℝ} (hκ : Integrable κ volume)
    (f : Domain → V) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    Lp V 2 (volume : Measure Domain) := (convolution_memLp_two hκ f hf hs).toLp _

theorem convolutionL2_ae {κ : Domain → ℝ} (hκ : Integrable κ volume)
    (f : Domain → V) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    convolutionL2 hκ f hf hs =ᵐ[volume] κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f := MemLp.coeFn_toLp _

def forcingL2 (f : Domain → V) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    Lp V 2 (volume : Measure Domain) :=
  (hf.continuous.memLp_of_hasCompactSupport (p := (2 : ℝ≥0∞)) hs).toLp f

theorem forcingL2_ae (f : Domain → V) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    forcingL2 f hf hs =ᵐ[volume] f := MemLp.coeFn_toLp _

section Hilbert
variable [InnerProductSpace ℝ V]

omit [NormedSpace ℝ V] in
theorem class_norm_sq (q : Lp V 2 (volume : Measure Domain)) (g : Domain → V)
    (hq : q =ᵐ[volume] g) : ‖q‖^2 = ∫ x, ‖g x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hq] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

theorem norm_convolutionL2_le {κ : Domain → ℝ} (hκ : Integrable κ volume)
    (f : Domain → V) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    ‖convolutionL2 hκ f hf hs‖ ≤ (∫ y, ‖κ y‖)*‖forcingL2 f hf hs‖ := by
  have hf2 : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hs
  have hij := hκ.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
    (hf2.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
  have hij' : Integrable (fun p : Domain × Domain => ‖κ p.2‖*‖f (p.1-p.2)‖^2) (volume.prod volume) := by
    simpa only [ContinuousLinearMap.mul_apply'] using hij
  have hi : Integrable (fun x => ∫ y, ‖κ y‖*‖f (x-y)‖^2) volume := hij.integral_prod_left
  have he := integral_mono_ae (square_convolution_integrable hκ f hf hs)
    (hi.const_mul (∫ y, ‖κ y‖)) (Eventually.of_forall fun x => pointwise_norm_sq_le hκ f hf.continuous hs x)
  have hF : (∫ x, ∫ y, ‖κ y‖*‖f (x-y)‖^2) = (∫ y, ‖κ y‖)*(∫ x, ‖f x‖^2) := by
    calc
      _ = ∫ y, ∫ x, ‖κ y‖*‖f (x-y)‖^2 := integral_integral_swap hij'
      _ = ∫ y, ‖κ y‖*(∫ x, ‖f x‖^2) := by
        apply integral_congr_ae
        filter_upwards with y
        rw [integral_const_mul]
        congr 1
        exact integral_sub_right_eq_self (fun x => ‖f x‖^2) y
      _ = _ := integral_mul_const _ _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _))).mp
  rw [class_norm_sq _ _ (convolutionL2_ae hκ f hf hs)]
  calc
    _ ≤ (∫ x, (∫ y, ‖κ y‖)*∫ y, ‖κ y‖*‖f (x-y)‖^2) := he
    _ = ((∫ y, ‖κ y‖)*‖forcingL2 f hf hs‖)^2 := by
      rw [integral_const_mul,hF,mul_pow,class_norm_sq _ _ (forcingL2_ae f hf hs)]
      ring

end Hilbert

end
end YangMillsUniqueness.Spatial.NewtonRegularizedL2Convolution
