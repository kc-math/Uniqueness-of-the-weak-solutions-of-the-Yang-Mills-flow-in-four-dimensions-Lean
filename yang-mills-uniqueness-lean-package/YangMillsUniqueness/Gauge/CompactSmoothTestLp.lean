import YangMillsUniqueness.Spatial.SmoothWeakGradient
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Analysis.Normed.Group.Bounded

/-! Same-value Lp realizations of compact smooth matrix tests and their
literal coordinate gradients on an arbitrary finite-volume measure.
The bounds needed for membership are derived from actual compact support. -/

namespace YangMillsUniqueness.Gauge.CompactSmoothTestLp
noncomputable section
open MeasureTheory Geometry Spatial Set Filter WeakCoulombAlignment
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1200000
variable {rank : ℕ} (μ : Measure Domain) [IsFiniteMeasure μ]

theorem matrix_memLp (p : ℝ≥0∞) (φ : Domain → MatrixFiber rank)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) : MemLp φ p μ := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hφ
  exact MemLp.of_bound hφ.aestronglyMeasurable C (Eventually.of_forall hC)

def value (p : ℝ≥0∞) (φ : Domain → MatrixFiber rank)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) : Lp (MatrixFiber rank) p μ :=
  (matrix_memLp μ p φ hφ hc).toLp φ

theorem value_ae (p : ℝ≥0∞) (φ : Domain → MatrixFiber rank)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) : value μ p φ hφ hc =ᵐ[μ] φ := MemLp.coeFn_toLp _

theorem gradient_memLp (φ : Domain → MatrixFiber rank)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    MemLp (BallPoincare.coordinateGradient φ) 2 μ := by
  apply MemLp.of_eval_piLp
  intro i
  have hd : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
    ((hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
  simpa only [SmoothWeakGradient.coordinateGradient_apply] using
    matrix_memLp μ 2 (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) hd
      (hc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1))

def gradient (φ : Domain → MatrixFiber rank)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) : Lp (CoefficientFiber rank) 2 μ :=
  (gradient_memLp μ φ hφ hc).toLp (BallPoincare.coordinateGradient φ)

theorem gradient_ae (φ : Domain → MatrixFiber rank)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    gradient μ φ hφ hc =ᵐ[μ] BallPoincare.coordinateGradient φ := MemLp.coeFn_toLp _

end
end YangMillsUniqueness.Gauge.CompactSmoothTestLp
