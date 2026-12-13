import YangMillsUniqueness.Spatial.NewtonRegularizedL2Jets
import YangMillsUniqueness.Spatial.NewtonRegularizedL2Convolution
import YangMillsUniqueness.Spatial.GlobalWeakHodge
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Uniform L2 Hessian control of actual regularized Newton potentials

The actual smooth potential has an L2 first gradient and its divergence
is the actual convolution with the positive source of mass 4 pi squared.
Constructed global div--curl regularity therefore controls its Hessian.
Distributional uniqueness identifies the constructed Hessian with the
classical Hessian of this same potential, without assuming that Hessian
belongs to L2.
-/

namespace YangMillsUniqueness.Spatial.NewtonRegularizedL2Hodge
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare WeakDerivativeConvolution
open NewtonFundamentalSolutionRegularization NewtonFundamentalSolutionMass
open NewtonRegularizedL2Jets WeakDivergence
open scoped ENNReal Topology ContDiff Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {ε : ℝ}

theorem weakGradient_unique_ae {q : Domain → MatrixFiber rank}
    {D D' : Domain → CoefficientFiber rank}
    (hD : ∀ i, LocallyIntegrable (fun x => D x i) volume)
    (hD' : ∀ i, LocallyIntegrable (fun x => D' x i) volume)
    (hw : WeakGradient univ q D) (hw' : WeakGradient univ q D') : D =ᵐ[volume] D' := by
  have he (i : Fin 4) : (fun x => D x i) =ᵐ[volume] fun x => D' x i := by
    apply ae_eq_of_integral_contDiff_smul_eq (hD i) (hD' i)
    intro φ hφ hs
    have h₁ := hw φ hφ hs (subset_univ _) i
    have h₂ := hw' φ hφ hs (subset_univ _) i
    simpa only [domainMeasure, Measure.restrict_univ] using
      neg_injective (h₁.2.2.symm.trans h₂.2.2)
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact PiLp.ext hx

theorem smooth_weakGradient_ae {q : Domain → MatrixFiber rank} (hq : ContDiff ℝ 1 q)
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (hw : WeakGradient univ q D) : D =ᵐ[volume] coordinateGradient q := by
  apply weakGradient_unique_ae
    (fun i => (GlobalWeakHodge.component_memLp D i).locallyIntegrable (by norm_num)) _ hw
    (SmoothWeakGradient.weakGradient_coordinateGradient hq univ)
  intro i
  exact ((hq.continuous_fderiv (by simp)).clm_apply continuous_const).locallyIntegrable

def forcing (f : Domain → ℝ) (M : MatrixFiber rank) (x : Domain) : MatrixFiber rank := f x • M

theorem smooth_forcing (f : Domain → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (M : MatrixFiber rank) :
    ContDiff ℝ (⊤ : ℕ∞) (forcing f M) := hf.smul contDiff_const

theorem compact_forcing (f : Domain → ℝ) (hs : HasCompactSupport f) (M : MatrixFiber rank) :
    HasCompactSupport (forcing f M) := hs.smul_right

theorem source_smooth_eq (f : Domain → ℝ) (M : MatrixFiber rank) :
    smooth f (sourceKernel ε M) = source ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] forcing f M := by
  funext x
  rw [smooth_apply]
  change (∫ y, f (x-y) • (source ε y • M)) = ∫ y, source ε y • (f (x-y) • M)
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by simp only [smul_smul]; rw [mul_comm]

def sourceL2 (hε : 0 < ε) (f : Domain → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (M : MatrixFiber rank) : Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  NewtonRegularizedL2Convolution.convolutionL2 (source_integrable hε) (forcing f M)
    (smooth_forcing f hf M) (compact_forcing f hs M)

theorem sourceL2_ae (hε : 0 < ε) (f : Domain → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (M : MatrixFiber rank) :
    sourceL2 hε f hf hs M =ᵐ[volume] smooth f (sourceKernel ε M) := by
  rw [source_smooth_eq]
  exact NewtonRegularizedL2Convolution.convolutionL2_ae _ _ _ _

theorem norm_sourceL2_le (hε : 0 < ε) (f : Domain → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (M : MatrixFiber rank) :
    ‖sourceL2 hε f hf hs M‖ ≤ (4 * Real.pi^2) *
      ‖NewtonRegularizedL2Convolution.forcingL2 (forcing f M) (smooth_forcing f hf M) (compact_forcing f hs M)‖ := by
  have he : (∫ y, ‖source ε y‖) = 4 * Real.pi^2 := by
    simp_rw [Real.norm_of_nonneg (source_nonneg ε _)]
    exact integral_source hε
  simpa only [sourceL2, he] using NewtonRegularizedL2Convolution.norm_convolutionL2_le
    (source_integrable hε) (forcing f M) (smooth_forcing f hf M) (compact_forcing f hs M)

theorem potential_trace (hε : 0 < ε) (f : Domain → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (M : MatrixFiber rank) (x : Domain) :
    (∑ i : Fin 4, coordinateGradient (fun y => coordinateGradient (potential ε f M) y i) x i) =
      -smooth f (sourceKernel ε M) x := by
  simp_rw [potential_second hε f hf hs M, smooth_apply]
  have hi (i : Fin 4) : Integrable (fun y => f (x-y) • hessianKernel ε M i i y) volume := by
    have h := (kernel_derivative_identity hf hs
      (SmoothWeakGradient.weakGradient_coordinateGradient ((smooth_firstKernel hε M i).of_le (by simp)) univ) x i).2.1
    simpa only [firstKernel_gradient hε M] using h
  rw [← integral_finsetSum _ (fun i _ => hi i), ← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    simp only [← Finset.smul_sum, hessianKernel, ← Finset.sum_smul, trace_hessian,
      sourceKernel, neg_smul, smul_neg]

theorem potential_divergence (hε : 0 < ε) (f : Domain → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (M : MatrixFiber rank) :
    HasDivergence univ (coordinateGradient (potential ε f M)) (fun x => -smooth f (sourceKernel ε M) x) := by
  have hp := smooth_potential hε f hf hs M
  have hr (i : Fin 4) : ContDiff ℝ 1 (fun x => coordinateGradient (potential ε f M) x i) :=
    ((hp.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).of_le (by simp)
  have hd := WeakPoissonCalculus.divergence_of_component_gradients
    (coordinateGradient (potential ε f M))
    (fun i => coordinateGradient (fun x => coordinateGradient (potential ε f M) x i))
    (fun i => SmoothWeakGradient.weakGradient_coordinateGradient (hr i) univ)
  apply WeakDivergence.congr_ae hd (EventuallyEq.refl _ _) _
  exact Eventually.of_forall fun x => potential_trace hε f hf hs M x

def gradientL2 (hε : 0 < ε) (f : Domain → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (M : MatrixFiber rank) : Lp (CoefficientFiber rank) 2 (volume : Measure Domain) :=
  (potential_gradient_memLp hε f hf hs M).toLp _

theorem gradientL2_ae (hε : 0 < ε) (f : Domain → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (M : MatrixFiber rank) :
    gradientL2 hε f hf hs M =ᵐ[volume] coordinateGradient (potential ε f M) := MemLp.coeFn_toLp _

theorem exists_hessian (hε : 0 < ε) (f : Domain → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (M : MatrixFiber rank) :
    ∃ H : Fin 4 → Lp (CoefficientFiber rank) 2 (volume : Measure Domain), ∀ i,
      H i =ᵐ[volume] coordinateGradient (fun x => coordinateGradient (potential ε f M) x i) ∧
        ‖H i‖ ≤ (4 * Real.pi^2) *
          ‖NewtonRegularizedL2Convolution.forcingL2 (forcing f M) (smooth_forcing f hf M) (compact_forcing f hs M)‖ := by
  have hw : WeakGradient univ (potential ε f M) (gradientL2 hε f hf hs M) := by
    apply SmoothWeakGradient.weakGradient_congr
      (SmoothWeakGradient.weakGradient_coordinateGradient ((smooth_potential hε f hf hs M).of_le (by simp)) univ)
      (EventuallyEq.refl _ _) _
    simpa only [domainMeasure, Measure.restrict_univ] using (gradientL2_ae hε f hf hs M).symm
  have hd : HasDivergence univ (gradientL2 hε f hf hs M)
      (fun x => (-sourceL2 hε f hf hs M : Lp (MatrixFiber rank) 2 (volume : Measure Domain)) x) := by
    apply WeakDivergence.congr_ae (potential_divergence hε f hf hs M)
    · simpa only [domainMeasure, Measure.restrict_univ] using (gradientL2_ae hε f hf hs M).symm
    · simp only [domainMeasure, Measure.restrict_univ]
      exact (sourceL2_ae hε f hf hs M).symm.neg.trans (Lp.coeFn_neg _).symm
  obtain ⟨H,hH⟩ := GlobalWeakHodge.exists_poisson_hessian (gradientL2 hε f hf hs M) hw (-sourceL2 hε f hf hs M) hd
  refine ⟨H, fun i => ⟨?_, ?_⟩⟩
  · have hwi : WeakGradient univ (fun x => coordinateGradient (potential ε f M) x i) (H i) := by
      apply SmoothWeakGradient.weakGradient_congr (hH i).1 _ (EventuallyEq.refl _ _)
      simp only [domainMeasure, Measure.restrict_univ]
      filter_upwards [gradientL2_ae hε f hf hs M] with x hx
      exact congrArg (fun a : CoefficientFiber rank => a i) hx
    apply smooth_weakGradient_ae _ (H i) hwi
    exact (((smooth_potential hε f hf hs M).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).of_le (by simp)
  · have hb : ‖H i‖ ≤ ‖sourceL2 hε f hf hs M‖ := by simpa only [norm_neg] using (hH i).2
    exact hb.trans (norm_sourceL2_le hε f hf hs M)

end
end YangMillsUniqueness.Spatial.NewtonRegularizedL2Hodge
