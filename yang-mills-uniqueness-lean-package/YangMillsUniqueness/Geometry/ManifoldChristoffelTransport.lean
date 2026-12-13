import YangMillsUniqueness.Geometry.ChristoffelWindowTransport
import YangMillsUniqueness.Geometry.TangentMetricTransition

/-! Actual Riemannian Christoffel transformation on restricted chart overlaps. -/

namespace YangMillsUniqueness.Geometry.ManifoldChristoffelTransport
noncomputable section
open Bundle Manifold Set Filter Spatial Spatial.WeakCoulombAlignment Spatial.C2ChartCoefficients
open ManifoldTangentMetric ManifoldSobolevChart MetricChristoffelCurvature
open scoped Bundle ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  (p q : M) (w : Window2)
  (hS : w.chart.source ⊆ (transition p q).source)
  (hA : EqOn w.chart (transition p q) w.chart.source)

include hS hA in
theorem metric_pullback : EqOn (metric p) (MetricPullbackDerivative.pullback w (metric q)) w.chart.source := by
  intro y hy
  have he : (w.chart : Domain → Domain) =ᶠ[𝓝 y] (transition p q) :=
    Filter.Eventually.mono (w.chart.open_source.mem_nhds hy) fun _ hz => hA hz
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have hJ : TangentMetricTransition.jacobianMatrix p q y =
      (ChristoffelWindowTransport.matrix w y).transpose := by
    ext a i
    rw [TangentMetricTransition.jacobianMatrix_apply, Matrix.transpose_apply]
    change _ = (fderiv ℝ w.chart y (EuclideanSpace.single i 1)) a
    rw [hd]
  have hm := TangentMetricTransition.metric_covariance p q (hS hy)
  rw [hJ, Matrix.transpose_transpose, ← hA hy] at hm
  exact hm.trans (ChristoffelWindowTransport.pullback_matrix w (metric q) y).symm

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

include hS hA in
theorem christoffel_law {y : Domain} (hy : y ∈ w.chart.source) (i j a : Fin 4) :
    (∑ k : Fin 4, jacobian w y k a * christoffel (metric p) y k i j) =
      hessian w y i j a + ∑ b : Fin 4, ∑ c : Fin 4,
        jacobian w y i b * jacobian w y j c * christoffel (metric q) (w.chart y) a b c := by
  have hq : w.chart y ∈ (chartAt Domain q).target := by
    rw [hA hy]
    exact (chartAt Domain q).map_source (hS hy).2
  exact ChristoffelWindowTransport.christoffel_law w (metric p) (metric q)
    (metric_pullback p q w hS hA) hy (metric_posDef p (hS hy).1) (metric_posDef q hq)
    (fun a b => ((metric_smooth_entry q a b).contDiffAt
      ((chartAt Domain q).open_target.mem_nhds hq)).differentiableAt (by simp)) i j a

end
end YangMillsUniqueness.Geometry.ManifoldChristoffelTransport
