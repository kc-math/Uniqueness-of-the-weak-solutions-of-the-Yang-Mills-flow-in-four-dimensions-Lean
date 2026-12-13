import YangMillsUniqueness.Geometry.BundleH1CriticalLocality
import YangMillsUniqueness.Geometry.BundleFiniteCurvatureConnection
import YangMillsUniqueness.Spatial.CompactSmoothOneFormH1
import YangMillsUniqueness.Spatial.OpenOneFormCurvature
import YangMillsUniqueness.Spatial.WeakCurvatureLie

/-! Every genuine initial proper-Lie H1 atlas connection, plus the actual
constructed smooth reference, has the literal local L2 curvature on each
compact chart patch. Critical integrability and reference H1 regularity
are proved. Compatibility of these local curvatures is still separate. -/

namespace YangMillsUniqueness.Geometry.PrincipalH1LocalCurvature
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment WeakExterior HilbertCurvature ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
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

abbrev Index := CompactBundleCover.indices (rank := rank) (E := E)
abbrev Initial := PrincipalLieH1Atlas.space (E := E) G
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := E)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := E)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := E)

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem reference_smooth (i : Index (rank := rank) (E := E)) (a : Fin 4) :
    ContDiffOn ℝ 1 (fun y => BundleFiniteCurvatureConnection.reference G d i y a)
      (SmoothBundleFrame.source (frames i) (frames i) (centers i)) :=
  (PrincipalReferenceSmooth.potential d (CompactReferenceDerivative.partition (rank := rank) (E := E))
    (CompactReferenceDerivative.partition_frames (rank := rank) (E := E)) i (centers i) a).of_le (by simp)

def referenceGraph (i : Index (rank := rank) (E := E)) : OneFormH1Space.Space (rank := rank) (patches i).U :=
  CompactSmoothOneFormH1.graph (patches i).compact (patches i).open_patch
    (SmoothBundleFrame.source_open (frames i) (frames i) (centers i)) (patches i).patch_compact
    (BundleFiniteCurvatureConnection.compact_reference_domain i)
    (BundleFiniteCurvatureConnection.reference G d i) (reference_smooth G d i)

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem referenceGraph_value_ae (i : Index (rank := rank) (E := E)) :
    OneFormH1Space.value (patches i).U (referenceGraph G d i) =ᵐ[domainMeasure (patches i).U]
      BundleFiniteCurvatureConnection.reference G d i :=
  CompactSmoothOneFormH1.graph_value_ae (patches i).compact (patches i).open_patch
    (SmoothBundleFrame.source_open (frames i) (frames i) (centers i)) (patches i).patch_compact
    (BundleFiniteCurvatureConnection.compact_reference_domain i)
    (BundleFiniteCurvatureConnection.reference G d i) (reference_smooth G d i)

def localGraph (i : Index (rank := rank) (E := E)) (a : Initial (E := E) G) :
    OneFormH1Space.Space (rank := rank) (patches i).U :=
  referenceGraph G d i+BundleAtlasH1Space.localValue centers patches frames i a.val

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem localGraph_value_ae (i : Index (rank := rank) (E := E)) (a : Initial (E := E) G) :
    OneFormH1Space.value (patches i).U (localGraph G d i a) =ᵐ[domainMeasure (patches i).U]
      BundleFiniteCurvatureConnection.localConnection G d i (PrincipalLieL2Atlas.h1Coefficient G a) := by
  rw [localGraph,map_add]
  filter_upwards [Lp.coeFn_add (OneFormH1Space.value (patches i).U (referenceGraph G d i))
      (OneFormH1Space.value (patches i).U (BundleAtlasH1Space.localValue centers patches frames i a.val)),
    referenceGraph_value_ae G d i] with y hs hr
  rw [hs]
  change OneFormH1Space.value (patches i).U (referenceGraph G d i) y+
    OneFormH1Space.value (patches i).U (BundleAtlasH1Space.localValue centers patches frames i a.val) y=_
  rw [hr]
  rfl

theorem localGraph_memLp_four (i : Index (rank := rank) (E := E)) (a : Initial (E := E) G) :
    MemLp (OneFormH1Space.value (patches i).U (localGraph G d i a)) 4 (domainMeasure (patches i).U) := by
  have hr := (memLp_congr_ae (referenceGraph_value_ae G d i)).mpr
    (BundleFiniteCurvatureConnection.reference_memLp G d i 4)
  have ha := BundleH1CriticalLocality.atlas_local_memLp_four a.val i
  rw [localGraph,map_add]
  exact (memLp_congr_ae (Lp.coeFn_add _ _)).mpr (hr.add ha)

def curvature (i : Index (rank := rank) (E := E)) (a : Initial (E := E) G) :
    Lp (TensorFiber rank) 2 (domainMeasure (patches i).U) :=
  OpenOneFormCurvature.curvature (patches i).U (localGraph G d i a) (localGraph_memLp_four G d i a)

theorem weak_curvature (i : Index (rank := rank) (E := E)) (a : Initial (E := E) G) :
    WeakCurvature (patches i).U
      (BundleFiniteCurvatureConnection.localConnection G d i (PrincipalLieL2Atlas.h1Coefficient G a))
      (curvature G d i a) :=
  (OpenOneFormCurvature.weak_curvature (patches i).U (localGraph G d i a)
    (localGraph_memLp_four G d i a)).congr (localGraph_value_ae G d i a) Filter.EventuallyEq.rfl

theorem curvature_skew (i : Index (rank := rank) (E := E)) (a : Initial (E := E) G) :
    ∀ᵐ y ∂domainMeasure (patches i).U, ∀ j k : Fin 4, curvature G d i a y j k= -curvature G d i a y k j :=
  OpenOneFormCurvature.curvature_skew (patches i).U (localGraph G d i a) (localGraph_memLp_four G d i a)

theorem curvature_mem_lie (i : Index (rank := rank) (E := E)) (a : Initial (E := E) G) :
    ∀ᵐ y ∂domainMeasure (patches i).U, ∀ j k : Fin 4, curvature G d i a y j k∈G.lie :=
  WeakCurvatureLie.curvature_mem G (patches i).U (patches i).open_patch _ _
    (BundleFiniteCurvatureConnection.localConnection_lie G d i (PrincipalLieL2Atlas.h1Coefficient G a))
    (weak_curvature G d i a)

theorem curvature_unique (i : Index (rank := rank) (E := E)) (a : Initial (E := E) G)
    (F : Lp (TensorFiber rank) 2 (domainMeasure (patches i).U))
    (hF : WeakCurvature (patches i).U
      (BundleFiniteCurvatureConnection.localConnection G d i (PrincipalLieL2Atlas.h1Coefficient G a)) F) :
    curvature G d i a=F :=
  weakCurvature_unique_open (patches i).U (patches i).open_patch _ _ _ (weak_curvature G d i a) hF

end
end YangMillsUniqueness.Geometry.PrincipalH1LocalCurvature
