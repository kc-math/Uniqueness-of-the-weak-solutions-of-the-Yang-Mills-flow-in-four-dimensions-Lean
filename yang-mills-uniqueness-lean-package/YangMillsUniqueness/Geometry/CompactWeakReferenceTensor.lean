import YangMillsUniqueness.Geometry.BundleReferenceTensorIndependence
import YangMillsUniqueness.Geometry.CompactBundleCover

/-! A concrete global weak reference tensor using the constructed compact
bundle cover. No finite cover or frame-domain contract is an input. -/

namespace YangMillsUniqueness.Geometry.CompactWeakReferenceTensor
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

set_option linter.defProp false in
def frameDomain (i : CompactBundleCover.indices (rank := rank) (E := E)) :
    MapsTo (chartAt Domain (CompactBundleCover.centers i)).symm (CompactBundleCover.patches i).K
      (CompactBundleCover.frames i).baseSet :=
  CompactBundleCover.pointPatch_frame (rank := rank) (E := E) i.val

abbrev Atlas := BundleAtlasH1Space.Space (CompactBundleCover.centers (rank := rank) (E := E))
  CompactBundleCover.patches CompactBundleCover.frames

def tensor (z : Atlas (rank := rank) (E := E)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x :=
  BundleReferenceTensorGluing.glued (rank := rank) (E := E)
    (CompactBundleCover.centers (rank := rank) (E := E)) CompactBundleCover.patches CompactBundleCover.frames
    frameDomain CompactBundleCover.covers z x

theorem local_realization (z : Atlas (rank := rank) (E := E)) (i : CompactBundleCover.indices (rank := rank) (E := E)) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (CompactBundleCover.patches i).region,
      tensor z x = LocalWeakReferenceTensor.representative (CompactBundleCover.frames i) (CompactBundleCover.patches i)
        (frameDomain i) (BundleAtlasH1Space.localValue CompactBundleCover.centers CompactBundleCover.patches CompactBundleCover.frames i z) x :=
  BundleReferenceTensorGluing.glued_ae (rank := rank) (E := E)
    (CompactBundleCover.centers (rank := rank) (E := E)) CompactBundleCover.patches CompactBundleCover.frames
    frameDomain CompactBundleCover.covers z i

theorem aemeasurable
    [MeasurableSpace (LocalTwoTensorMeasurable.Total (rank := rank) (E := E))]
    [BorelSpace (LocalTwoTensorMeasurable.Total (rank := rank) (E := E))] (z : Atlas (rank := rank) (E := E)) :
    AEMeasurable (fun x => (⟨x, tensor z x⟩ : LocalTwoTensorMeasurable.Total (rank := rank) (E := E)))
      (RiemannianVolume.volume (M := M)) :=
  BundleReferenceTensorGluing.glued_aemeasurable (rank := rank) (E := E)
    (CompactBundleCover.centers (rank := rank) (E := E)) CompactBundleCover.patches CompactBundleCover.frames
    frameDomain CompactBundleCover.covers z

abbrev Space := GlobalBundleH1Classes.Space (CompactBundleCover.centers (rank := rank) (E := E))
  CompactBundleCover.patches CompactBundleCover.frames

def derivative (a : Space (rank := rank) (E := E)) : BundleReferenceTensorGluing.TensorClasses (E := E) :=
  BundleReferenceTensorGluing.derivative (rank := rank) (E := E)
    (CompactBundleCover.centers (rank := rank) (E := E)) CompactBundleCover.patches CompactBundleCover.frames
    frameDomain CompactBundleCover.covers a

end
end YangMillsUniqueness.Geometry.CompactWeakReferenceTensor
