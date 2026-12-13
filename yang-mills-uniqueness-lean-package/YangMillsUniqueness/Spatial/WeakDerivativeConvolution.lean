import YangMillsUniqueness.Spatial.WeakCoulombAlignment
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Genuine smooth convolution of an actual distributional gradient

A compactly supported smooth scalar kernel produces a smooth matrix field
from a locally integrable field. Its genuine Frechet coordinate derivative
is identified with convolution of the distributional gradient by testing
`WeakGradient` with the reflected translated kernel. The identity is proved,
not supplied as a derivative-identification hypothesis.

This is a global-space smoothing step. It does not assert strong L2
convergence of an approximate identity or extend a ball Sobolev field across
its boundary; those are further steps for density on a ball.
-/

namespace YangMillsUniqueness.Spatial.WeakDerivativeConvolution

noncomputable section
open MeasureTheory Geometry Set ContinuousLinearMap
open WeakCoulombAlignment
open scoped Convolution ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2

variable {rank : ℕ}

/-- Scalar smoothing written with the kernel on the right so that the
library differentiation theorem applies directly. -/
def smooth (κ : Domain → ℝ) (q : Domain → MatrixFiber rank) : Domain → MatrixFiber rank :=
  q ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] κ

@[simp] theorem smooth_apply (κ : Domain → ℝ) (q : Domain → MatrixFiber rank) (x : Domain) :
    smooth κ q x = ∫ y, κ (x - y) • q y := rfl

/-- This is also the usual scalar-kernel convolution. -/
theorem smooth_eq_convolution (κ : Domain → ℝ) (q : Domain → MatrixFiber rank) :
    smooth κ q = κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] q := by
  exact convolution_flip (μ := volume) (f := κ) (g := q)
    (ContinuousLinearMap.lsmul ℝ ℝ)

/-- Smoothing is genuinely C-infinity, with no regularity assumed of the
weak derivative. -/
theorem contDiff_smooth {κ : Domain → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hs : HasCompactSupport κ) {q : Domain → MatrixFiber rank}
    (hq : LocallyIntegrable q volume) : ContDiff ℝ ∞ (smooth κ q) :=
  hs.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ).flip hq hκ

/-- The test function for identifying the derivative is an actual smooth
compactly supported reflected translate. -/
theorem reflected_kernel_admissible {κ : Domain → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hs : HasCompactSupport κ) (x : Domain) :
    ContDiff ℝ ∞ (fun y => κ (x - y)) ∧ HasCompactSupport (fun y => κ (x - y)) := by
  exact ⟨hκ.comp (contDiff_const.sub contDiff_id),
    hs.comp_homeomorph (Homeomorph.subLeft x)⟩

theorem testDerivative_reflected {κ : Domain → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (x y : Domain) (i : Fin 4) :
    testDerivative (fun z => κ (x - z)) y i = -testDerivative κ (x - y) i := by
  have hd := ((hκ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp y
    ((hasFDerivAt_id y).const_sub x)
  simp only [Function.comp_def, id_eq] at hd
  rw [testDerivative, hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg, testDerivative]

/-- On a domain, only the support of the reflected kernel needs to stay
inside the domain. The weak equation supplies all the needed integrability. -/
theorem kernel_derivative_identity_on {κ : Domain → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hs : HasCompactSupport κ) {U : Set Domain} {q : Domain → MatrixFiber rank}
    {D : Domain → CoefficientFiber rank} (hweak : WeakGradient U q D)
    (x : Domain) (hinside : tsupport (fun y => κ (x - y)) ⊆ U) (i : Fin 4) :
    Integrable (fun y => testDerivative κ (x - y) i • q y) volume ∧
      Integrable (fun y => κ (x - y) • D y i) volume ∧
      (∫ y, testDerivative κ (x - y) i • q y) = ∫ y, κ (x - y) • D y i := by
  obtain ⟨ht, hc⟩ := reflected_kernel_admissible hκ hs x
  have h := hweak (fun y => κ (x - y)) ht hc hinside i
  simp only [testDerivative_reflected hκ, neg_smul, integral_neg] at h
  have hkzero : ∀ y, y ∉ U → κ (x - y) = 0 := by
    intro y hy
    exact image_eq_zero_of_notMem_tsupport (f := fun z => κ (x - z))
      (fun hmem => hy (hinside hmem))
  have hdzero : ∀ y, y ∉ U → testDerivative κ (x - y) i = 0 := by
    intro y hy
    have hn : y ∉ tsupport (fun z => κ (x - z)) := fun hmem => hy (hinside hmem)
    have hz : testDerivative (fun z => κ (x - z)) y i = 0 := by
      rw [testDerivative, fderiv_of_notMem_tsupport ℝ hn, zero_apply]
    rwa [testDerivative_reflected hκ, neg_eq_zero] at hz
  have hzq : ∀ y, y ∉ U → testDerivative κ (x - y) i • q y = 0 :=
    fun y hy => by rw [hdzero y hy, zero_smul]
  have hzD : ∀ y, y ∉ U → κ (x - y) • D y i = 0 :=
    fun y hy => by rw [hkzero y hy, zero_smul]
  have hqi : IntegrableOn (fun y => testDerivative κ (x - y) i • q y) U volume :=
    integrable_neg_iff.mp h.1
  have hDi : IntegrableOn (fun y => κ (x - y) • D y i) U volume := h.2.1
  refine ⟨hqi.integrable_of_forall_notMem_eq_zero hzq,
    hDi.integrable_of_forall_notMem_eq_zero hzD, ?_⟩
  have heq := neg_injective h.2.2
  change (∫ y in U, testDerivative κ (x - y) i • q y) =
    ∫ y in U, κ (x - y) • D y i at heq
  simpa only [setIntegral_eq_integral_of_forall_compl_eq_zero hzq,
    setIntegral_eq_integral_of_forall_compl_eq_zero hzD] using heq

/-- Global distributional integration by parts transfers the kernel
derivative to the actual weak gradient. -/
theorem kernel_derivative_identity {κ : Domain → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hs : HasCompactSupport κ) {q : Domain → MatrixFiber rank}
    {D : Domain → CoefficientFiber rank} (hweak : WeakGradient univ q D)
    (x : Domain) (i : Fin 4) :
    Integrable (fun y => testDerivative κ (x - y) i • q y) volume ∧
      Integrable (fun y => κ (x - y) • D y i) volume ∧
      (∫ y, testDerivative κ (x - y) i • q y) = ∫ y, κ (x - y) • D y i :=
  kernel_derivative_identity_on hκ hs hweak x (subset_univ _) i

/-- Actual Frechet coordinate derivatives of the smoothed field equal
convolution of the weak derivative, at every spatial point. -/
theorem fderiv_smooth_coordinate {κ : Domain → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hs : HasCompactSupport κ) {q : Domain → MatrixFiber rank}
    (hq : LocallyIntegrable q volume) {D : Domain → CoefficientFiber rank}
    (hweak : WeakGradient univ q D) (x : Domain) (i : Fin 4) :
    fderiv ℝ (smooth κ q) x (EuclideanSpace.single i 1) =
      ∫ y, κ (x - y) • D y i := by
  have hk1 : ContDiff ℝ 1 κ := hκ.of_le (by simp)
  unfold smooth
  rw [(hs.hasFDerivAt_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ).flip hq hk1 x).fderiv]
  rw [convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ).flip hq
    (hs.fderiv ℝ) (hk1.continuous_fderiv (by norm_num))]
  exact (kernel_derivative_identity hκ hs hweak x i).2.2

/-- Local-domain version: the zero extension, or any locally integrable
extension, can be smoothed at a point whose kernel remains inside the domain. -/
theorem fderiv_smooth_coordinate_on {κ : Domain → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hs : HasCompactSupport κ) {q : Domain → MatrixFiber rank}
    (hq : LocallyIntegrable q volume) {U : Set Domain} {D : Domain → CoefficientFiber rank}
    (hweak : WeakGradient U q D) (x : Domain)
    (hinside : tsupport (fun y => κ (x - y)) ⊆ U) (i : Fin 4) :
    fderiv ℝ (smooth κ q) x (EuclideanSpace.single i 1) =
      ∫ y, κ (x - y) • D y i := by
  have hk1 : ContDiff ℝ 1 κ := hκ.of_le (by simp)
  unfold smooth
  rw [(hs.hasFDerivAt_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ).flip hq hk1 x).fderiv]
  rw [convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ).flip hq
    (hs.fderiv ℝ) (hk1.continuous_fderiv (by norm_num))]
  exact (kernel_derivative_identity_on hκ hs hweak x hinside i).2.2

/-- L2 fields meet the local integrability assumption automatically. -/
theorem fderiv_smooth_coordinate_of_memLp {κ : Domain → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hs : HasCompactSupport κ) {q : Domain → MatrixFiber rank}
    (hq : MemLp q 2 volume) {D : Domain → CoefficientFiber rank}
    (hweak : WeakGradient univ q D) (x : Domain) (i : Fin 4) :
    fderiv ℝ (smooth κ q) x (EuclideanSpace.single i 1) =
      ∫ y, κ (x - y) • D y i :=
  fderiv_smooth_coordinate hκ hs (hq.locallyIntegrable (by norm_num)) hweak x i

/-- A genuine normalized smooth bump is an admissible kernel. This is a
concrete nonzero family, since its integral is one. -/
theorem normalized_bump_smoothing (φ : ContDiffBump (0 : Domain))
    {q : Domain → MatrixFiber rank} (hq : MemLp q 2 volume)
    {D : Domain → CoefficientFiber rank} (hweak : WeakGradient univ q D) :
    (∫ x, φ.normed volume x) = 1 ∧
      ContDiff ℝ ∞ (smooth (φ.normed volume) q) ∧
      ∀ x i, fderiv ℝ (smooth (φ.normed volume) q) x (EuclideanSpace.single i 1) =
        ∫ y, φ.normed volume (x - y) • D y i := by
  refine ⟨φ.integral_normed, contDiff_smooth φ.contDiff_normed φ.hasCompactSupport_normed
    (hq.locallyIntegrable (by norm_num)), ?_⟩
  exact fun x i => fderiv_smooth_coordinate_of_memLp φ.contDiff_normed
    φ.hasCompactSupport_normed hq hweak x i

end
end YangMillsUniqueness.Spatial.WeakDerivativeConvolution
