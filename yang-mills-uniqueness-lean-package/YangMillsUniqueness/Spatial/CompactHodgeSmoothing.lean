import YangMillsUniqueness.Spatial.WeakDivergence
import YangMillsUniqueness.Spatial.LpMollification
import YangMillsUniqueness.Spatial.GlobalWeakGradientLimit

/-!
# Quantitative smoothing of compactly supported weak div--curl fields

The actual distributional curl and divergence determine the smooth
convolution's classical curl and divergence. The proved compact-support
Hodge identity bounds its full derivative energy uniformly by the L2
data. No weak derivative of the original one-form is assumed.
-/

namespace YangMillsUniqueness.Spatial.CompactHodgeSmoothing

noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment WeakDerivativeConvolution WeakDivergence
open CompactSupportHodge CoordinateCurvature BallPoincare LpMollification
open scoped ENNReal Topology Convolution ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem component_memLp (a : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    {A : Domain → CoefficientFiber rank} (ha : a =ᵐ[volume] A) (i : Fin 4) :
    MemLp (fun x => A x i) 2 volume :=
  ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).comp_memLp' (Lp.memLp a)).ae_eq
    (ha.mono fun _ hx => congrArg (fun v : CoefficientFiber rank => v i) hx)

def curlTensor (A : MatrixConnection rank) (x : Domain) : HilbertCurvature.TensorFiber rank :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (exteriorDerivative A x i))

theorem twoFormNormSq_eq (A : MatrixConnection rank) (x : Domain) :
    twoFormNormSq (exteriorDerivative A x) = (1/2:ℝ)*‖curlTensor A x‖^2 := by
  simp only [twoFormNormSq, curlTensor, PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply]

theorem average_curl_ae (φ : ContDiffBump (0 : Domain)) {A : Domain → CoefficientFiber rank}
    (hA : ∀ i, LocallyIntegrable (fun x => A x i) volume)
    (C : Lp (HilbertCurvature.TensorFiber rank) 2 (volume : Measure Domain))
    (hcurl : WeakExterior.WeakCurl univ A C) :
    average φ C =ᵐ[volume] curlTensor (smoothing (φ.normed volume) A) := by
  filter_upwards [average_ae_pointwise φ C] with x hx
  rw [hx]
  ext i j
  change ((φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] C) x) i j = _
  rw [convolution_eq_swap]
  change ((∫ y, φ.normed volume (x-y) • C y) i) j = _
  change _ = exteriorDerivative (smoothing (φ.normed volume) A) x i j
  rw [smoothing_curl φ.contDiff_normed φ.hasCompactSupport_normed hA hcurl]
  have hi : Integrable (fun y => φ.normed volume (x-y) • C y) volume :=
    φ.hasCompactSupport_normed.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
      ((Lp.memLp C).locallyIntegrable (by norm_num)) φ.continuous_normed x
  let P : HilbertCurvature.TensorFiber rank →L[ℝ] MatrixFiber rank :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j).comp
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i)
  have hp := P.integral_comp_comm hi
  change P (∫ y, φ.normed volume (x-y) • C y) = _
  simpa only [map_smul, P, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
    WeakDerivativeConvolution.smooth_apply] using hp.symm

theorem average_divergence_ae (φ : ContDiffBump (0 : Domain)) {A : Domain → CoefficientFiber rank}
    (hA : ∀ i, LocallyIntegrable (fun x => A x i) volume)
    (f : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (hdiv : HasDivergence univ A f) :
    average φ f =ᵐ[volume] divergence (smoothing (φ.normed volume) A) := by
  filter_upwards [average_ae_pointwise φ f] with x hx
  rw [hx, smoothing_divergence φ.contDiff_normed φ.hasCompactSupport_normed hA hdiv, smooth_eq_convolution]

theorem smoothing_compact (φ : ContDiffBump (0 : Domain)) {A : Domain → CoefficientFiber rank}
    (hs : ∀ i, HasCompactSupport (fun x => A x i)) (i : Fin 4) :
    HasCompactSupport (fun x => smoothing (φ.normed volume) A x i) :=
  (hs i).convolution (L := (ContinuousLinearMap.lsmul ℝ ℝ).flip) φ.hasCompactSupport_normed

theorem norm_sq_of_ae {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (q : Lp V 2 (volume : Measure Domain)) {f : Domain → V} (hf : q =ᵐ[volume] f) :
    ‖q‖^2 = ∫ x, ‖f x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  simp only [hx, real_inner_self_eq_norm_sq]

theorem smoothing_energy_eq (φ : ContDiffBump (0 : Domain))
    {A : Domain → CoefficientFiber rank} (hA : ∀ i, LocallyIntegrable (fun x => A x i) volume)
    (hs : ∀ i, HasCompactSupport (fun x => A x i))
    (C : Lp (HilbertCurvature.TensorFiber rank) 2 (volume : Measure Domain))
    (f : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (hcurl : WeakExterior.WeakCurl univ A C) (hdiv : HasDivergence univ A f) :
    (∫ x, gradientNormSq (smoothing (φ.normed volume) A) x) =
      (1/2:ℝ)*‖average φ C‖^2 + ‖average φ f‖^2 := by
  rw [integral_hodge_energy (smoothing (φ.normed volume) A)
    (fun i => (contDiff_smooth φ.contDiff_normed φ.hasCompactSupport_normed (hA i)).of_le
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))
    (smoothing_compact φ hs)]
  simp_rw [twoFormNormSq_eq]
  rw [integral_const_mul, ← norm_sq_of_ae _ (average_curl_ae φ hA C hcurl),
    ← norm_sq_of_ae _ (average_divergence_ae φ hA f hdiv)]

theorem smoothing_energy_le (φ : ContDiffBump (0 : Domain))
    {A : Domain → CoefficientFiber rank} (hA : ∀ i, LocallyIntegrable (fun x => A x i) volume)
    (hs : ∀ i, HasCompactSupport (fun x => A x i))
    (C : Lp (HilbertCurvature.TensorFiber rank) 2 (volume : Measure Domain))
    (f : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (hcurl : WeakExterior.WeakCurl univ A C) (hdiv : HasDivergence univ A f) :
    (∫ x, gradientNormSq (smoothing (φ.normed volume) A) x) ≤ (‖C‖+‖f‖)^2 := by
  rw [smoothing_energy_eq φ hA hs C f hcurl hdiv]
  have hC := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg C)).mpr (norm_average_le φ C)
  have hf := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg f)).mpr (norm_average_le φ f)
  nlinarith [norm_nonneg C, norm_nonneg f, sq_nonneg ‖C‖]

end
end YangMillsUniqueness.Spatial.CompactHodgeSmoothing
