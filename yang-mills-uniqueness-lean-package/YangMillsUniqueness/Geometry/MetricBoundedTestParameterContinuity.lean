import YangMillsUniqueness.Geometry.MetricPatchCovariantPairing
import YangMillsUniqueness.Spatial.BoundedWeakLieTestStratum
import Mathlib.Topology.Sequences

/-! At each fixed bare L2 connection, the metric velocity expression
is continuous on each bounded weak test stratum in the L2 value and
weak derivative topology. Uniform boundedness supplies the rough
commutator limit; L-infinity norm convergence is not required. -/

namespace YangMillsUniqueness.Geometry.MetricBoundedTestParameterContinuity
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric MetricPatchWeakPairing MetricPatchCovariantPairing
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)
  (G : ClosedMatrixGroup rank) (K : Set Domain) (n : ℕ)

theorem continuous_expression (v a : OneSpace (rank := rank) s) (F : TwoSpace (rank := rank) s) :
    Continuous (fun P : BoundedWeakLieTestStratum.Test G s.U K n =>
      onePair s v P.two+curvaturePair s F P.tensor a P.bounded) := by
  apply continuous_iff_seqContinuous.mpr
  intro R P hR
  have hQ := (BoundedWeakLieTestStratum.Test.continuous_two.tendsto P).comp hR
  have hD := (BoundedWeakLieTestStratum.Test.continuous_tensor.tendsto P).comp hR
  exact (tendsto_onePair s v (fun j => (R j).two) P.two hQ).add
    (tendsto_curvaturePair s F a (fun j => (R j).two) P.two (fun j => (R j).tensor) P.tensor
      (fun j => (R j).bounded) P.bounded (fun j => (R j).bounded_bound) P.bounded_bound
      (fun j => (R j).bounded_ae.symm) P.bounded_ae.symm hQ hD)

end
end YangMillsUniqueness.Geometry.MetricBoundedTestParameterContinuity
