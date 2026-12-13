import YangMillsUniqueness.Geometry.GlobalBundleH1Classes
import YangMillsUniqueness.Geometry.CompactBundleCover

/-!
# A constructed complete space of global bundle H1 one-forms

Compactness constructs the finite chart/frame cover. The objects are
actual global AE section classes, identified bijectively with the
complete weak H1 atlas. The metric is its graph metric; independence
of the H1 topology under arbitrary changes of atlas remains separate.
-/

namespace YangMillsUniqueness.Geometry.CompactBundleH1Space
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [CompactSpace M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]

abbrev centers := CompactBundleCover.centers (rank := rank) (E := E)
abbrev patches := CompactBundleCover.patches (rank := rank) (E := E)
abbrev frames := CompactBundleCover.frames (rank := rank) (E := E)
abbrev Atlas := BundleAtlasH1Space.Space (centers (rank := rank) (E := E)) (patches (rank := rank) (E := E)) (frames (rank := rank) (E := E))
abbrev Space := GlobalBundleH1Classes.Space (centers (rank := rank) (E := E)) (patches (rank := rank) (E := E)) (frames (rank := rank) (E := E))

instance metricSpace : MetricSpace (Space (rank := rank) (E := E)) :=
  GlobalBundleH1Classes.graphMetric _ _ _ (CompactBundleCover.covers (rank := rank) (E := E))
    (CompactBundleCover.frame_domain (rank := rank) (E := E))

instance completeSpace : CompleteSpace (Space (rank := rank) (E := E)) :=
  GlobalBundleH1Classes.complete _ _ _ (CompactBundleCover.covers (rank := rank) (E := E))
    (CompactBundleCover.frame_domain (rank := rank) (E := E))

def atlasIsometry : Atlas (rank := rank) (E := E) ≃ᵢ Space (rank := rank) (E := E) :=
  GlobalBundleH1Classes.atlasIsometry _ _ _ (CompactBundleCover.covers (rank := rank) (E := E))
    (CompactBundleCover.frame_domain (rank := rank) (E := E))

abbrev representative (a : Space (rank := rank) (E := E)) := GlobalBundleH1Classes.rep a.val

omit [BorelSpace M] [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem representative_localH1 (a : Space (rank := rank) (E := E)) :
    BundleAtlasReconstruction.HasLocalH1 (centers (rank := rank) (E := E)) (patches (rank := rank) (E := E)) (frames (rank := rank) (E := E))
      (representative a) := a.property

theorem exists_unique (A : ∀ x : M, TangentSpace I x →L[ℝ] E x)
    (hA : BundleAtlasReconstruction.HasLocalH1 (centers (rank := rank) (E := E)) (patches (rank := rank) (E := E)) (frames (rank := rank) (E := E)) A) :
    ∃! z : Atlas (rank := rank) (E := E), ∀ᵐ x ∂(RiemannianVolume.volume (M := M)),
      A x = BundleAtlasGluing.glued (centers (rank := rank) (E := E)) (patches (rank := rank) (E := E)) (frames (rank := rank) (E := E))
        (CompactBundleCover.covers (rank := rank) (E := E)) z x :=
  BundleAtlasReconstruction.exists_unique _ _ _ (CompactBundleCover.frame_domain (rank := rank) (E := E))
    (CompactBundleCover.covers (rank := rank) (E := E)) A hA

variable [MeasurableSpace (LocalBundleMeasurable.Total (rank := rank) (E := E))]
  [BorelSpace (LocalBundleMeasurable.Total (rank := rank) (E := E))]

theorem representative_aemeasurable (a : Space (rank := rank) (E := E)) :
    AEMeasurable (fun x => (⟨x, representative a x⟩ : LocalBundleMeasurable.Total (rank := rank) (E := E)))
      (RiemannianVolume.volume (M := M)) :=
  GlobalBundleH1Classes.representative_aemeasurable _ _ _ (CompactBundleCover.covers (rank := rank) (E := E))
    (CompactBundleCover.frame_domain (rank := rank) (E := E)) a

end
end YangMillsUniqueness.Geometry.CompactBundleH1Space
