import YangMillsUniqueness.Geometry.ManifoldTangentMetric
import YangMillsUniqueness.Geometry.ChartCovariantL2

/-! The Christoffel L2 construction for the actual smooth manifold
metric. Local C1 regularity is derived from the bundle metric and the
tangent coordinate frame rather than supplied as a separate premise. -/

namespace YangMillsUniqueness.Geometry.ManifoldMetricCovariant
noncomputable section
open Bundle Manifold MeasureTheory Set Spatial Spatial.WeakCoulombAlignment
open ManifoldTangentMetric
open scoped Bundle ContDiff ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : NormedAddCommGroup (Matrix (Fin 4) (Fin 4) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin 4 → Fin 4 → ℝ))
local instance : NormedSpace ℝ (Matrix (Fin 4) (Fin 4) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin 4 → Fin 4 → ℝ))
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

theorem metric_c1 (p : M) : ContDiffOn ℝ 1 (metric p) (chartAt Domain p).target :=
  contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => (metric_smooth_entry p i j).of_le (by simp)

variable {rank : ℕ} (p : M) (w : NonlinearChartMeasure.Window) (hw : w.chart.source ⊆ (chartAt Domain p).target)

def covariant (A : Lp (CoefficientFiber rank) 2 w.sourceMeasure)
    (D : Lp (HilbertCurvature.TensorFiber rank) 2 w.sourceMeasure) :
    Lp (HilbertCurvature.TensorFiber rank) 2 w.sourceMeasure :=
  ChartCovariantL2.covariant w (metric p) ((metric_c1 p).mono hw) (fun _ hx => metric_posDef p (hw hx)) A D

theorem norm_covariant_le (A : Lp (CoefficientFiber rank) 2 w.sourceMeasure)
    (D : Lp (HilbertCurvature.TensorFiber rank) 2 w.sourceMeasure) :
    ‖covariant p w hw A D‖ ≤ ‖D‖ +
      CompactChartOperator.bound w (ChartCovariantL2.operatorField (rank := rank) (metric p)) * ‖A‖ :=
  ChartCovariantL2.norm_covariant_le w (metric p) ((metric_c1 p).mono hw) (fun _ hx => metric_posDef p (hw hx)) A D

theorem exterior_cancellation (A : Lp (CoefficientFiber rank) 2 w.sourceMeasure)
    (D : Lp (HilbertCurvature.TensorFiber rank) 2 w.sourceMeasure) : ∀ᵐ x ∂w.sourceMeasure, ∀ i j : Fin 4,
    covariant p w hw A D x j i - covariant p w hw A D x i j = D x j i - D x i j :=
  ChartCovariantL2.ae_exterior_cancellation w (metric p) ((metric_c1 p).mono hw)
    (fun _ hx => metric_posDef p (hw hx)) A D

end
end YangMillsUniqueness.Geometry.ManifoldMetricCovariant
