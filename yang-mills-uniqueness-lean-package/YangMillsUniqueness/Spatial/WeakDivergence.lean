import YangMillsUniqueness.Spatial.WeakCurl
import YangMillsUniqueness.Spatial.WeakDerivativeConvolution

/-!
# Genuine weak divergence and convolution of div--curl data

The divergence predicate uses every compact C-infinity scalar test and
matrix-valued Bochner integrals. Reflected kernels transfer the actual
distributional divergence and curl to the classical derivatives of a
smooth convolution. No first derivatives of the original one-form are
assumed.
-/

namespace YangMillsUniqueness.Spatial.WeakDivergence

noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment WeakDerivativeConvolution CoordinateCurvature CompactSupportHodge
open scoped ENNReal Topology Convolution ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {rank : ℕ}

def HasDivergence (U : Set Domain) (a : Domain → CoefficientFiber rank)
    (f : Domain → MatrixFiber rank) : Prop :=
  ∀ φ : Domain → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∀ i : Fin 4, Integrable (fun x => testDerivative φ x i • a x i) (domainMeasure U)) ∧
      Integrable (fun x => φ x • f x) (domainMeasure U) ∧
      (∑ i : Fin 4, ∫ x, testDerivative φ x i • a x i ∂domainMeasure U) =
        -(∫ x, φ x • f x ∂domainMeasure U)

theorem congr_ae {U : Set Domain} {a b : Domain → CoefficientFiber rank}
    {f g : Domain → MatrixFiber rank} (h : HasDivergence U a f)
    (hab : a =ᵐ[domainMeasure U] b) (hfg : f =ᵐ[domainMeasure U] g) : HasDivergence U b g := by
  intro φ hφ hs hu
  obtain ⟨hi, hf, he⟩ := h φ hφ hs hu
  have ha (i : Fin 4) : (fun x => testDerivative φ x i • a x i) =ᵐ[domainMeasure U]
      fun x => testDerivative φ x i • b x i := hab.mono fun x hx => by
        change testDerivative φ x i • a x i = testDerivative φ x i • b x i
        rw [hx]
  have hg : (fun x => φ x • f x) =ᵐ[domainMeasure U] fun x => φ x • g x :=
    hfg.mono fun x hx => by change φ x • f x = φ x • g x; rw [hx]
  refine ⟨fun i => (hi i).congr (ha i), hf.congr hg, ?_⟩
  simp_rw [← integral_congr_ae (ha _)]
  rw [← integral_congr_ae hg]
  exact he

theorem kernel_divergence_identity {κ : Domain → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hs : HasCompactSupport κ) {a : Domain → CoefficientFiber rank}
    {f : Domain → MatrixFiber rank} (hdiv : HasDivergence univ a f) (x : Domain) :
    (∑ i : Fin 4, ∫ y, testDerivative κ (x-y) i • a y i) = ∫ y, κ (x-y) • f y := by
  obtain ⟨ht, hc⟩ := reflected_kernel_admissible hκ hs x
  have he := (hdiv (fun y => κ (x-y)) ht hc (subset_univ _)).2.2
  simp only [domainMeasure, Measure.restrict_univ, testDerivative_reflected hκ,
    neg_smul, integral_neg, Finset.sum_neg_distrib] at he
  exact neg_injective he

theorem fderiv_smooth_kernel {κ : Domain → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hs : HasCompactSupport κ) {q : Domain → MatrixFiber rank}
    (hq : LocallyIntegrable q volume) (x : Domain) (i : Fin 4) :
    fderiv ℝ (smooth κ q) x (EuclideanSpace.single i 1) =
      ∫ y, testDerivative κ (x-y) i • q y := by
  have hk1 : ContDiff ℝ 1 κ := hκ.of_le (by simp)
  unfold smooth
  rw [(hs.hasFDerivAt_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ).flip hq hk1 x).fderiv]
  rw [convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ).flip hq
    (hs.fderiv ℝ) (hk1.continuous_fderiv (by simp))]
  rfl

def smoothing (κ : Domain → ℝ) (a : Domain → CoefficientFiber rank) : MatrixConnection rank :=
  fun x i => smooth κ (fun y => a y i) x

theorem smoothing_derivative {κ : Domain → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hs : HasCompactSupport κ) {a : Domain → CoefficientFiber rank}
    (ha : ∀ i, LocallyIntegrable (fun x => a x i) volume) (x : Domain) (i j : Fin 4) :
    derivativeArray (smoothing κ a) x i j = ∫ y, testDerivative κ (x-y) i • a y j := by
  change fderiv ℝ (smooth κ (fun y => a y j)) x (EuclideanSpace.basisFun (Fin 4) ℝ i) = _
  rw [EuclideanSpace.basisFun_apply]
  exact fderiv_smooth_kernel hκ hs (ha j) x i

theorem smoothing_divergence {κ : Domain → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hs : HasCompactSupport κ) {a : Domain → CoefficientFiber rank}
    (ha : ∀ i, LocallyIntegrable (fun x => a x i) volume)
    {f : Domain → MatrixFiber rank} (hdiv : HasDivergence univ a f) (x : Domain) :
    divergence (smoothing κ a) x = smooth κ f x := by
  simp only [divergence, smoothing_derivative hκ hs ha, smooth_apply]
  exact kernel_divergence_identity hκ hs hdiv x

theorem smoothing_curl {κ : Domain → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hs : HasCompactSupport κ) {a : Domain → CoefficientFiber rank}
    (ha : ∀ i, LocallyIntegrable (fun x => a x i) volume)
    {C : Domain → HilbertCurvature.TensorFiber rank} (hcurl : WeakExterior.WeakCurl univ a C)
    (x : Domain) (i j : Fin 4) : exteriorDerivative (smoothing κ a) x i j =
      smooth κ (fun y => C y i j) x := by
  obtain ⟨ht, hc⟩ := reflected_kernel_admissible hκ hs x
  have he := (hcurl (fun y => κ (x-y)) ht hc (subset_univ _) i j).2.2.2
  simp only [domainMeasure, Measure.restrict_univ, testDerivative_reflected hκ,
    neg_smul, integral_neg] at he
  rw [exteriorDerivative, smoothing_derivative hκ hs ha, smoothing_derivative hκ hs ha, smooth_apply]
  have hn := congrArg Neg.neg he
  simp only [neg_neg] at hn
  convert hn using 1; abel

end
end YangMillsUniqueness.Spatial.WeakDivergence
