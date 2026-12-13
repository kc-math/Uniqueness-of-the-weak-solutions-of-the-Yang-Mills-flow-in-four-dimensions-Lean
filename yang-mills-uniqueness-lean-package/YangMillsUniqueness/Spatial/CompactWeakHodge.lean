import YangMillsUniqueness.Spatial.CompactHodgeSmoothing

/-!
# Constructed H1 regularity from compact L2 div--curl data

Start with only an L2 one-form and L2 distributional curl/divergence.
For a compactly supported representative, actual smooth convolutions
have uniformly bounded derivatives by the compact Hodge identity.
Strong L2 convergence and constructed weak derivative limits produce
the missing H1 derivatives. This is a regularity theorem, not an a priori
estimate conditional on already supplied derivatives.
-/

namespace YangMillsUniqueness.Spatial.CompactWeakHodge

noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment WeakDerivativeConvolution WeakDivergence
open CompactSupportHodge CoordinateCurvature BallPoincare LpMollification
open CompactHodgeSmoothing
open scoped ENNReal Topology Convolution ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem average_component_ae (φ : ContDiffBump (0 : Domain))
    (a : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    {A : Domain → CoefficientFiber rank} (ha : a =ᵐ[volume] A) (i : Fin 4) :
    average φ (GlobalWeakGradientLimit.projection i a) =ᵐ[volume]
      fun x => smoothing (φ.normed volume) A x i := by
  have hp : GlobalWeakGradientLimit.projection i a =ᵐ[volume] fun x => A x i :=
    (GlobalWeakGradientLimit.projection_ae i a).trans (ha.mono fun _ hx =>
      congrArg (fun v : CoefficientFiber rank => v i) hx)
  have he := convolution_congr ((ContinuousLinearMap.lsmul ℝ ℝ).flip)
    hp (EventuallyEq.refl (ae volume) (φ.normed volume))
  have h := average_ae_pointwise φ (GlobalWeakGradientLimit.projection i a)
  rw [← smooth_eq_convolution, show smooth (φ.normed volume) (GlobalWeakGradientLimit.projection i a) =
    smooth (φ.normed volume) (fun x => A x i) from he] at h
  exact h

theorem coordinateGradient_compact {q : Domain → MatrixFiber rank} (hq : HasCompactSupport q) :
    HasCompactSupport (coordinateGradient q) :=
  (hq.fderiv ℝ).comp_left
    (g := fun L : Domain →L[ℝ] MatrixFiber rank =>
      WithLp.toLp 2 (fun i : Fin 4 => L (EuclideanSpace.basisFun (Fin 4) ℝ i))) (by ext i; rfl)

def gradientLp (φ : ContDiffBump (0 : Domain))
    {A : Domain → CoefficientFiber rank} (hA : ∀ i, LocallyIntegrable (fun x => A x i) volume)
    (hs : ∀ i, HasCompactSupport (fun x => A x i)) (i : Fin 4) :
    Lp (CoefficientFiber rank) 2 (volume : Measure Domain) :=
  ((continuous_coordinateGradient
    ((contDiff_smooth φ.contDiff_normed φ.hasCompactSupport_normed (hA i)).of_le (by simp))).memLp_of_hasCompactSupport
      (coordinateGradient_compact (smoothing_compact φ hs i))).toLp _

theorem gradientLp_ae (φ : ContDiffBump (0 : Domain))
    {A : Domain → CoefficientFiber rank} (hA : ∀ i, LocallyIntegrable (fun x => A x i) volume)
    (hs : ∀ i, HasCompactSupport (fun x => A x i)) (i : Fin 4) :
    gradientLp φ hA hs i =ᵐ[volume] coordinateGradient (fun x => smoothing (φ.normed volume) A x i) :=
  MemLp.coeFn_toLp _

theorem coordinateGradient_norm_sq_le (A : MatrixConnection rank) (x : Domain) (j : Fin 4) :
    ‖coordinateGradient (fun y => A y j) x‖^2 ≤ gradientNormSq A x := by
  change ‖WithLp.toLp 2 (fun i : Fin 4 => derivativeArray A x i j)‖^2 ≤ _
  rw [PiLp.norm_sq_eq_of_L2]
  have he : gradientNormSq A x = ∑ k : Fin 4, ∑ i : Fin 4, ‖derivativeArray A x i k‖^2 :=
    Finset.sum_comm
  rw [he]
  exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun i _ => sq_nonneg ‖derivativeArray A x i k‖) (Finset.mem_univ j)

theorem norm_gradientLp_le (φ : ContDiffBump (0 : Domain))
    {A : Domain → CoefficientFiber rank} (hA : ∀ i, LocallyIntegrable (fun x => A x i) volume)
    (hs : ∀ i, HasCompactSupport (fun x => A x i))
    (C : Lp (HilbertCurvature.TensorFiber rank) 2 (volume : Measure Domain))
    (f : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (hcurl : WeakExterior.WeakCurl univ A C) (hdiv : HasDivergence univ A f) (j : Fin 4) :
    ‖gradientLp φ hA hs j‖ ≤ ‖C‖+‖f‖ := by
  have hn := norm_sq_of_ae _ (gradientLp_ae φ hA hs j)
  have hq : Integrable (fun x => ‖coordinateGradient (fun y => smoothing (φ.normed volume) A y j) x‖^2) volume :=
    ((Lp.memLp (gradientLp φ hA hs j)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).congr (by
      filter_upwards [gradientLp_ae φ hA hs j] with x hx
      rw [hx])
  have hi (i k : Fin 4) : Integrable
      (fun x => ‖derivativeArray (smoothing (φ.normed volume) A) x i k‖^2) volume := by
    simpa only [real_inner_self_eq_norm_sq] using derivative_inner_integrable
      (smoothing (φ.normed volume) A)
      (fun k => (contDiff_smooth φ.contDiff_normed φ.hasCompactSupport_normed (hA k)).of_le (by simp))
      (smoothing_compact φ hs) i k i k
  have hg : Integrable (gradientNormSq (smoothing (φ.normed volume) A)) volume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi i k
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hn]
  exact (integral_mono hq hg (fun x => coordinateGradient_norm_sq_le _ x j)).trans
    (smoothing_energy_le φ hA hs C f hcurl hdiv)

theorem exists_derivatives (a : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    {A : Domain → CoefficientFiber rank} (ha : a =ᵐ[volume] A)
    (hs : ∀ i, HasCompactSupport (fun x => A x i))
    (C : Lp (HilbertCurvature.TensorFiber rank) 2 (volume : Measure Domain))
    (f : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (hcurl : WeakExterior.WeakCurl univ A C) (hdiv : HasDivergence univ A f) :
    ∃ D : Fin 4 → Lp (CoefficientFiber rank) 2 (volume : Measure Domain),
      ∀ i, WeakGradient univ (fun x => A x i) (D i) ∧ ‖D i‖ ≤ ‖C‖+‖f‖ := by
  have hA (i : Fin 4) : LocallyIntegrable (fun x => A x i) volume :=
    (component_memLp a ha i).locallyIntegrable (by norm_num)
  have hex (i : Fin 4) : ∃ D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain),
      WeakGradient univ (GlobalWeakGradientLimit.projection i a) D ∧ ‖D‖ ≤ ‖C‖+‖f‖ := by
    apply GlobalWeakGradientLimit.exists_weakGradient_limit (l := atTop)
      (q := fun n => average (shrinkingBump n) (GlobalWeakGradientLimit.projection i a))
      (D := fun n => gradientLp (shrinkingBump n) hA hs i)
    · apply Eventually.of_forall
      intro n
      apply SmoothWeakGradient.weakGradient_congr
        (SmoothWeakGradient.weakGradient_coordinateGradient
          ((contDiff_smooth ((shrinkingBump n).contDiff_normed (μ := volume)) ((shrinkingBump n).hasCompactSupport_normed (μ := volume))
            (hA i)).of_le (by simp)) univ)
        (by simpa only [domainMeasure, Measure.restrict_univ, smoothing] using
          (average_component_ae (shrinkingBump n) a ha i).symm)
        (by simpa only [domainMeasure, Measure.restrict_univ, smoothing] using
          (gradientLp_ae (shrinkingBump n) hA hs i).symm)
    · exact Eventually.of_forall fun n => norm_gradientLp_le (shrinkingBump n) hA hs C f hcurl hdiv i
    · exact average_tendsto shrinkingBump_radius_tendsto _
  choose D hD hbound using hex
  refine ⟨D, fun i => ⟨?_, hbound i⟩⟩
  apply SmoothWeakGradient.weakGradient_congr (hD i) _ (EventuallyEq.refl _ _)
  simpa only [domainMeasure, Measure.restrict_univ] using
    (GlobalWeakGradientLimit.projection_ae i a).trans
      (ha.mono fun _ hx => congrArg (fun v : CoefficientFiber rank => v i) hx)

end
end YangMillsUniqueness.Spatial.CompactWeakHodge
