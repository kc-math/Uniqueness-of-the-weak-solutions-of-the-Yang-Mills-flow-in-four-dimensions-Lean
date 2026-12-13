import YangMillsUniqueness.Geometry.PrincipalReferenceOneForm
import YangMillsUniqueness.Geometry.IntrinsicEnergyAtlasIndependence

/-! Metric and principal compatibility of the very same completed compact
reference, from genuine smooth adjoint transition cocycle data. This
geometric data must still be instantiated in the final Struwe bundle model. -/

namespace YangMillsUniqueness.Geometry.CompactPrincipalReference
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (G : ClosedMatrixGroup rank)
  (d : PrincipalFrameCocycle.Data G (CompactBundleCover.frames (rank := rank) (E := E)))

include d in
omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem orthogonal_changes : CompactReferenceMetric.OrthogonalChanges (rank := rank) (E := E) :=
  PrincipalFrameCocycle.orthogonal_changes G _ d

def potential (j : CompactBundleCover.indices (rank := rank) (E := E)) (p : M) (y : Domain) (i : Fin 4) : MatrixFiber rank :=
  PrincipalReferenceCoefficients.potential d (CompactReferenceDerivative.partition (rank := rank) (E := E)) j p y i

omit [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem coefficient_action (j : CompactBundleCover.indices (rank := rank) (E := E)) (p : M) {y : Domain}
    (hy : y ∈ SmoothBundleFrame.source (CompactBundleCover.frames j) (CompactBundleCover.frames j) p)
    (i : Fin 4) (u : MatrixFiber rank) :
    CompactReferenceWeakH1.coefficients (CompactBundleCover.frames j) p y i u = ⁅potential G d j p y i,u⁆ :=
  PrincipalReferenceCoefficients.coefficient_action d _ (CompactReferenceDerivative.partition_frames (rank := rank) (E := E)) j p hy i u

omit [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem potential_mem_lie (j : CompactBundleCover.indices (rank := rank) (E := E)) (p : M) {y : Domain}
    (hy : y ∈ SmoothBundleFrame.source (CompactBundleCover.frames j) (CompactBundleCover.frames j) p) (i : Fin 4) :
    potential G d j p y i ∈ G.lie :=
  PrincipalReferenceCoefficients.potential_mem_lie d _ (CompactReferenceDerivative.partition_frames (rank := rank) (E := E)) j p hy i

include d in
omit [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem metric_compatible {s t : ∀ x, E x}
    (hs : BundleFlatDerivative.Smooth (rank := rank) s) (ht : BundleFlatDerivative.Smooth (rank := rank) t)
    (x : M) (v : TangentSpace I x) :
    ManifoldVectorDerivative.derivative (fun y => CompactReferenceMetric.form (rank := rank) y (s y) (t y)) x v =
      CompactReferenceMetric.form (rank := rank) x (CompactReferenceDerivative.derivative (rank := rank) s x v) (t x) +
        CompactReferenceMetric.form (rank := rank) x (s x) (CompactReferenceDerivative.derivative (rank := rank) t x v) :=
  CompactReferenceMetric.metric_compatible (orthogonal_changes G d) hs ht x v

include d in
theorem intrinsic_uniform_bounds : ∃ l U : ℝ, 0 < l ∧ 0 < U ∧ ∀ z : CompactIntrinsicEnergy.Atlas (rank := rank) (E := E),
    l * ‖z‖ ^ 2 ≤ CompactIntrinsicEnergy.energy z ∧ CompactIntrinsicEnergy.energy z ≤ U * ‖z‖ ^ 2 :=
  CompactIntrinsicEnergy.exists_uniform_bounds (orthogonal_changes G d)

include d in
theorem intrinsic_complete (z : ℕ → CompactIntrinsicEnergy.Atlas (rank := rank) (E := E))
    (hz : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, CompactIntrinsicEnergy.energy (z m-z n) < ε) :
    ∃ w : CompactIntrinsicEnergy.Atlas (rank := rank) (E := E),
      Tendsto (fun n => CompactIntrinsicEnergy.energy (z n-w)) atTop (𝓝 0) :=
  CompactIntrinsicEnergy.complete (orthogonal_changes G d) z hz

end
end YangMillsUniqueness.Geometry.CompactPrincipalReference
