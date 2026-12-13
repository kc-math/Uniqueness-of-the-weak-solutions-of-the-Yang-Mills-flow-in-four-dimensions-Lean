import YangMillsUniqueness.Geometry.MetricCoulombFlux
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Smoothness of the actual determinant-density inverse-metric weights.
The inverse entries are derived from the literal adjugate formula, so no
regularity of a separately supplied coefficient field is assumed. -/

namespace YangMillsUniqueness.Geometry.SmoothMetricFluxCoefficients
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial Spatial.WeakCoulombAlignment
open ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000

theorem determinant_smooth {U : Set Domain}
    (A : Domain → Matrix (Fin 4) (Fin 4) ℝ)
    (hA : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A x i j) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (A x).det) U := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _
  exact contDiffOn_const.mul (contDiffOn_prod fun i _ => hA (σ i) i)

theorem adjugate_smooth {U : Set Domain}
    (A : Domain → Matrix (Fin 4) (Fin 4) ℝ)
    (hA : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A x i j) U) (i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (A x).adjugate i j) U := by
  simp only [Matrix.adjugate_apply]
  apply determinant_smooth
  intro a b
  by_cases h : a=j
  · subst a
    have he : (fun x : Domain => (A x).updateRow j (Pi.single i 1) j b) =
        (fun _ : Domain => (Pi.single i (1 : ℝ) : Fin 4 → ℝ) b) := by
      funext x
      exact congrFun (Matrix.updateRow_self (M := A x) (i := j) (b := Pi.single i 1)) b
    rw [he]
    exact contDiffOn_const
  · simpa only [Matrix.updateRow_ne h] using hA a b

theorem inverse_smooth {U : Set Domain}
    (A : Domain → Matrix (Fin 4) (Fin 4) ℝ)
    (hA : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A x i j) U)
    (hdet : ∀ x ∈ U, (A x).det ≠ 0) (i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (A x)⁻¹ i j) U := by
  have he : (fun x => (A x)⁻¹ i j) = fun x => ((A x).det)⁻¹ * (A x).adjugate i j := by
    funext x
    rw [Matrix.inv_def,Ring.inverse_eq_inv']
    rfl
  rw [he]
  exact ((determinant_smooth A hA).inv hdet).mul (adjugate_smooth A hA i j)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M)

def coefficient (i j : Fin 4) (y : Domain) : ℝ :=
  ChartMetricGram.density (metric p) y * (metric p y)⁻¹ j i

theorem density_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
    (ChartMetricGram.density (metric p)) (chartAt Domain p).target :=
  (determinant_smooth (metric p) (metric_smooth_entry p)).sqrt
    (fun _y hy => (metric_posDef p hy).det_pos.ne')

theorem coefficient_smooth (i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coefficient p i j) (chartAt Domain p).target :=
  (density_smooth p).mul (inverse_smooth (metric p) (metric_smooth_entry p)
    (fun _y hy => (metric_posDef p hy).det_pos.ne') j i)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem field_apply {rank : ℕ} {y : Domain} (hy : y ∈ (chartAt Domain p).target)
    (A : CoefficientFiber rank) (i : Fin 4) :
    MetricCoulombFlux.field p y A i = ∑ j : Fin 4, coefficient p i j y • A j := by
  simp only [MetricCoulombFlux.field,smul_apply,PiLp.smul_apply]
  change RiemannianChartVolume.density p y • (∑ j : Fin 4, (metric p y)⁻¹ j i • A j) = _
  rw [RiemannianChartVolume.density_eq p hy,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => (smul_smul _ _ _).symm.symm

end
end YangMillsUniqueness.Geometry.SmoothMetricFluxCoefficients
