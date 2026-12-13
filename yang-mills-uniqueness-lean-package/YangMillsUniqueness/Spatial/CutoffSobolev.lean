import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Actual four-dimensional cutoff Sobolev estimates

This uses Mathlib's proved Gagliardo--Nirenberg--Sobolev inequality, not a
Sobolev inequality supplied as a hypothesis. The base is a four-dimensional
real normed space with Haar measure. The cutoff and field are C1 and the
cutoff has compact support. The differentiated cutoff term is retained.

Extension to weak Sobolev fields, curved charts, and normal boundary conditions
is not supplied by the compact-support Euclidean result.
-/

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace YangMillsUniqueness.Spatial

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Critical `L4` control from the actual Frechet derivative in dimension four. -/
theorem critical_sobolev_four (μ : Measure E) [IsAddHaarMeasure μ]
    (hdim : Module.finrank ℝ E = 4) {u : E → V}
    (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    eLpNorm u 4 μ ≤
      (eLpNormLESNormFDerivOfEqInnerConst μ 2 : ℝ≥0∞) * eLpNorm (fderiv ℝ u) 2 μ := by
  apply eLpNorm_le_eLpNorm_fderiv_of_eq_inner μ hu hsupp
    (p := 2) (p' := 4) (by norm_num)
  · omega
  · norm_num [hdim]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Differentiating a cutoff gives two terms, including `dφ ⊗ u`. -/
theorem norm_fderiv_cutoff_le {φ : E → ℝ} {u : E → V} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    ‖fderiv ℝ (fun y => φ y • u y) x‖ ≤
      ‖φ x‖ * ‖fderiv ℝ u x‖ + ‖fderiv ℝ φ x‖ * ‖u x‖ := by
  rw [fderiv_fun_smul hφ hu]
  simpa only [norm_smul, ContinuousLinearMap.norm_smulRight_apply] using
    norm_add_le (φ x • fderiv ℝ u x) ((fderiv ℝ φ x).smulRight (u x))

/-- A genuine cutoff inequality with its complete derivative contribution. -/
theorem cutoff_sobolev_four (μ : Measure E) [IsAddHaarMeasure μ]
    (hdim : Module.finrank ℝ E = 4) {φ : E → ℝ} {u : E → V}
    (hφ : ContDiff ℝ 1 φ) (hu : ContDiff ℝ 1 u)
    (hsupp : HasCompactSupport φ) :
    eLpNorm (fun x => φ x • u x) 4 μ ≤
      (eLpNormLESNormFDerivOfEqInnerConst μ 2 : ℝ≥0∞) *
        (eLpNorm (fun x => ‖φ x‖ * ‖fderiv ℝ u x‖) 2 μ +
          eLpNorm (fun x => ‖fderiv ℝ φ x‖ * ‖u x‖) 2 μ) := by
  have hcompact : HasCompactSupport (fun x => φ x • u x) := hsupp.smul_right
  have hsob := critical_sobolev_four μ hdim (hφ.smul hu) hcompact
  have hder : eLpNorm (fderiv ℝ (fun x => φ x • u x)) 2 μ ≤
      eLpNorm (fun x => ‖φ x‖ * ‖fderiv ℝ u x‖) 2 μ +
        eLpNorm (fun x => ‖fderiv ℝ φ x‖ * ‖u x‖) 2 μ := by
    apply (eLpNorm_mono_real
      ((hφ.smul hu).continuous_fderiv (by norm_num)).aestronglyMeasurable
      (fun x => norm_fderiv_cutoff_le
      (hφ.differentiable (by norm_num) x) (hu.differentiable (by norm_num) x))).trans
    exact eLpNorm_add_le (by norm_num)
  exact hsob.trans (mul_le_mul_right hder _)

/-- The usual scaled cutoff bound. Taking `L = C/r` displays the lower-order
term which cannot be dropped in the localized estimates. -/
theorem cutoff_sobolev_four_of_derivative_bound (μ : Measure E) [IsAddHaarMeasure μ]
    (hdim : Module.finrank ℝ E = 4) {φ : E → ℝ} {u : E → V}
    (hφ : ContDiff ℝ 1 φ) (hu : ContDiff ℝ 1 u)
    (hsupp : HasCompactSupport φ) (L : ℝ≥0)
    (hcutoff : ∀ x, ‖fderiv ℝ φ x‖ ≤ L) :
    eLpNorm (fun x => φ x • u x) 4 μ ≤
      (eLpNormLESNormFDerivOfEqInnerConst μ 2 : ℝ≥0∞) *
        (eLpNorm (fun x => φ x • fderiv ℝ u x) 2 μ +
          L * eLpNorm u 2 μ) := by
  have hderiv : eLpNorm (fun x => ‖fderiv ℝ φ x‖ * ‖u x‖) 2 μ ≤
      L * eLpNorm u 2 μ := by
    apply eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    · exact ((hφ.continuous_fderiv (by norm_num)).norm.mul hu.continuous.norm).aestronglyMeasurable
    ·
      exact Filter.Eventually.of_forall (fun x => by
        change ‖‖fderiv ℝ φ x‖ * ‖u x‖‖ ≤ (L : ℝ) * ‖u x‖
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hcutoff x) (norm_nonneg _))
  have hnorm : eLpNorm (fun x => ‖φ x‖ * ‖fderiv ℝ u x‖) 2 μ =
      eLpNorm (fun x => φ x • fderiv ℝ u x) 2 μ := by
    simpa only [norm_smul] using
      (eLpNorm_norm (f := fun x => φ x • fderiv ℝ u x) (p := 2) (μ := μ)
        (hφ.continuous.smul (hu.continuous_fderiv (by norm_num))).aestronglyMeasurable)
  have h := cutoff_sobolev_four μ hdim hφ hu hsupp
  rw [hnorm] at h
  exact h.trans (mul_le_mul_right (add_le_add_right hderiv _) _)

end YangMillsUniqueness.Spatial
