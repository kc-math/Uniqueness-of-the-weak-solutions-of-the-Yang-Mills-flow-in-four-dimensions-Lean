import YangMillsUniqueness.Geometry.L2HodgeEnergy

/-!
# Constructed full-space div--curl regularity and Poisson Hessians

An arbitrary global L2 one-form with L2 distributional curl and divergence
has constructed global H1 derivatives. Compact support of the original
field is not required. All derivatives of its smooth convolutions are
proved L2 using differentiated compact kernels before integration by
parts is applied. The same argument constructs global L2 Hessians of
actual weak Poisson solutions.
-/

namespace YangMillsUniqueness.Spatial.GlobalWeakHodge

noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment WeakDerivativeConvolution WeakDivergence
open CompactSupportHodge CoordinateCurvature BallPoincare LpMollification
open CompactHodgeSmoothing SobolevConvolutionDerivatives
open scoped ENNReal Topology Convolution ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem component_memLp (a : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) (i : Fin 4) :
    MemLp (fun x => a x i) 2 volume :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).comp_memLp' (Lp.memLp a)

theorem smoothing_jet (φ : ContDiffBump (0 : Domain))
    (a : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) (i : Fin 4) :
    TwoJetLp (fun x => smoothing (φ.normed volume) a x i) :=
  twoJetLp_smooth φ.contDiff_normed φ.hasCompactSupport_normed (component_memLp a i)

theorem smoothing_gradient_memLp (φ : ContDiffBump (0 : Domain))
    (a : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) (i : Fin 4) :
    MemLp (coordinateGradient (fun x => smoothing (φ.normed volume) a x i)) 2 volume :=
  MemLp.of_eval_piLp (fun j => (smoothing_jet φ a i).2.1 j)

def gradientLp (φ : ContDiffBump (0 : Domain))
    (a : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) (i : Fin 4) :
    Lp (CoefficientFiber rank) 2 (volume : Measure Domain) := (smoothing_gradient_memLp φ a i).toLp _

theorem gradientLp_ae (φ : ContDiffBump (0 : Domain))
    (a : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) (i : Fin 4) :
    gradientLp φ a i =ᵐ[volume] coordinateGradient (fun x => smoothing (φ.normed volume) a x i) :=
  MemLp.coeFn_toLp _

theorem smoothing_energy_eq (φ : ContDiffBump (0 : Domain))
    (a : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (C : Lp (HilbertCurvature.TensorFiber rank) 2 (volume : Measure Domain))
    (f : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (hcurl : WeakExterior.WeakCurl univ a C) (hdiv : HasDivergence univ a f) :
    (∫ x, gradientNormSq (smoothing (φ.normed volume) a) x) =
      (1/2:ℝ)*‖average φ C‖^2 + ‖average φ f‖^2 := by
  have ha (i : Fin 4) := (component_memLp a i).locallyIntegrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))
  rw [L2HodgeEnergy.integral_hodge_energy (smoothing (φ.normed volume) a)
    (fun i => (contDiff_smooth φ.contDiff_normed φ.hasCompactSupport_normed (ha i)).of_le
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) (smoothing_jet φ a)]
  simp_rw [twoFormNormSq_eq]
  rw [integral_const_mul, ← norm_sq_of_ae _ (average_curl_ae φ ha C hcurl),
    ← norm_sq_of_ae _ (average_divergence_ae φ ha f hdiv)]

theorem norm_gradientLp_le (φ : ContDiffBump (0 : Domain))
    (a : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (C : Lp (HilbertCurvature.TensorFiber rank) 2 (volume : Measure Domain))
    (f : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (hcurl : WeakExterior.WeakCurl univ a C) (hdiv : HasDivergence univ a f) (j : Fin 4) :
    ‖gradientLp φ a j‖ ≤ ‖C‖+‖f‖ := by
  have hn := norm_sq_of_ae _ (gradientLp_ae φ a j)
  have hm : Integrable (fun x => ‖coordinateGradient (fun y => smoothing (φ.normed volume) a y j) x‖^2) volume :=
    (smoothing_gradient_memLp φ a j).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have he : (∫ x, gradientNormSq (smoothing (φ.normed volume) a) x) ≤ (‖C‖+‖f‖)^2 := by
    rw [smoothing_energy_eq φ a C f hcurl hdiv]
    have hC := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg C)).mpr (norm_average_le φ C)
    have hf := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg f)).mpr (norm_average_le φ f)
    nlinarith [norm_nonneg C, norm_nonneg f, sq_nonneg ‖C‖]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hn]
  exact (integral_mono hm (L2HodgeEnergy.gradient_integrable _ (smoothing_jet φ a))
    (fun x => CompactWeakHodge.coordinateGradient_norm_sq_le _ x j)).trans he

theorem exists_derivatives (a : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (C : Lp (HilbertCurvature.TensorFiber rank) 2 (volume : Measure Domain))
    (f : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (hcurl : WeakExterior.WeakCurl univ a C) (hdiv : HasDivergence univ a f) :
    ∃ D : Fin 4 → Lp (CoefficientFiber rank) 2 (volume : Measure Domain),
      ∀ i, WeakGradient univ (fun x => a x i) (D i) ∧ ‖D i‖ ≤ ‖C‖+‖f‖ := by
  have ha (i : Fin 4) := (component_memLp a i).locallyIntegrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))
  have hex (i : Fin 4) : ∃ D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain),
      WeakGradient univ (GlobalWeakGradientLimit.projection i a) D ∧ ‖D‖ ≤ ‖C‖+‖f‖ := by
    apply GlobalWeakGradientLimit.exists_weakGradient_limit (l := atTop)
      (q := fun n => average (shrinkingBump n) (GlobalWeakGradientLimit.projection i a))
      (D := fun n => gradientLp (shrinkingBump n) a i)
    · apply Eventually.of_forall
      intro n
      apply SmoothWeakGradient.weakGradient_congr
        (SmoothWeakGradient.weakGradient_coordinateGradient
          ((contDiff_smooth ((shrinkingBump n).contDiff_normed (μ := volume))
            ((shrinkingBump n).hasCompactSupport_normed (μ := volume)) (ha i)).of_le (by simp)) univ)
      · simpa only [domainMeasure, Measure.restrict_univ, smoothing] using
          (CompactWeakHodge.average_component_ae (shrinkingBump n) a (EventuallyEq.refl _ _) i).symm
      · simpa only [domainMeasure, Measure.restrict_univ, smoothing] using (gradientLp_ae (shrinkingBump n) a i).symm
    · exact Eventually.of_forall fun n => norm_gradientLp_le (shrinkingBump n) a C f hcurl hdiv i
    · exact average_tendsto shrinkingBump_radius_tendsto _
  choose D hD hbound using hex
  refine ⟨D, fun i => ⟨?_, hbound i⟩⟩
  apply SmoothWeakGradient.weakGradient_congr (hD i) _ (EventuallyEq.refl _ _)
  simpa only [domainMeasure, Measure.restrict_univ] using GlobalWeakGradientLimit.projection_ae i a

theorem exists_poisson_hessian {q : Domain → MatrixFiber rank}
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) (hw : WeakGradient univ q D)
    (f : Lp (MatrixFiber rank) 2 (volume : Measure Domain)) (hf : HasDivergence univ D f) :
    ∃ H : Fin 4 → Lp (CoefficientFiber rank) 2 (volume : Measure Domain),
      ∀ i, WeakGradient univ (fun x => D x i) (H i) ∧ ‖H i‖ ≤ ‖f‖ := by
  have hc : WeakExterior.WeakCurl univ D (0 : Lp (HilbertCurvature.TensorFiber rank) 2 volume) := by
    apply (WeakPoissonCalculus.weakCurl_gradient hw).congr (EventuallyEq.refl _ _) _
    simp only [domainMeasure, Measure.restrict_univ]
    change (fun _ : Domain => (0 : HilbertCurvature.TensorFiber rank)) =ᵐ[volume]
      (0 : Lp (HilbertCurvature.TensorFiber rank) 2 volume)
    filter_upwards [Lp.coeFn_zero (HilbertCurvature.TensorFiber rank) 2 (volume : Measure Domain)]
      with x hx
    exact hx.symm
  simpa only [norm_zero, zero_add] using exists_derivatives D 0 f hc hf

end
end YangMillsUniqueness.Spatial.GlobalWeakHodge
