import YangMillsUniqueness.Geometry.LocalBundleH1Space
import YangMillsUniqueness.Geometry.BundleOneFormTransition
import YangMillsUniqueness.Geometry.CompatibleHilbertAtlas

/-!
# Complete compatible H1 data on a finite bundle atlas

Every admitted relatively compact geometric overlap window is tested.
Its coordinate maps agree with the actual manifold chart transitions;
its target-fiber maps are the actual bundle frame changes. Bounded L2
transport makes each compatibility condition closed. The resulting
Hilbert space is complete. Global measurable-section gluing and atlas
independence remain separate identification theorems.

The finite chart family is supplied. Construction of a family covering
the manifold and proof that these compatible classes are exactly global
bundle Sobolev sections are not implicit in the completeness theorem.
-/

namespace YangMillsUniqueness.Geometry.BundleAtlasH1Space
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch ManifoldSobolevChart
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  {ι : Type*} [Fintype ι] (centers : ι → M) (patches : ∀ i, Patch (centers i))
  (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ i, MemTrivializationAtlas (frames i)]

structure Overlap (i j : ι) where
  center : M
  frame : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)
  frame_mem : MemTrivializationAtlas frame
  K : Set Domain
  U : Set Domain
  compact : IsCompact K
  nonempty : K.Nonempty
  open_patch : IsOpen U
  patch_compact : U ⊆ K
  leftChart : OpenPartialHomeomorph Domain Domain
  rightChart : OpenPartialHomeomorph Domain Domain
  left_smooth : ContDiffOn ℝ 1 leftChart leftChart.source
  left_inverse : ContDiffOn ℝ 1 leftChart.symm leftChart.target
  right_smooth : ContDiffOn ℝ 1 rightChart rightChart.source
  right_inverse : ContDiffOn ℝ 1 rightChart.symm rightChart.target
  compact_left : K ⊆ leftChart.source
  compact_right : K ⊆ rightChart.source
  left_source : leftChart.source ⊆ (transition center (centers i)).source
  right_source : rightChart.source ⊆ (transition center (centers j)).source
  left_agrees : EqOn leftChart (transition center (centers i)) leftChart.source
  right_agrees : EqOn rightChart (transition center (centers j)) rightChart.source
  left_base : ContinuousOn (chartAt Domain center).symm leftChart.source
  right_base : ContinuousOn (chartAt Domain center).symm rightChart.source
  left_frame_domain : MapsTo (chartAt Domain center).symm leftChart.source ((frames i).baseSet ∩ frame.baseSet)
  right_frame_domain : MapsTo (chartAt Domain center).symm rightChart.source ((frames j).baseSet ∩ frame.baseSet)
  left_image : leftChart '' U ⊆ (patches i).U
  right_image : rightChart '' U ⊆ (patches j).U

namespace Overlap
variable {centers patches frames} {i j : ι} (o : Overlap centers patches frames i j)

def leftWindow : NonlinearChartMeasure.Window :=
  ⟨o.leftChart, o.left_smooth, o.left_inverse, o.K, o.compact, o.nonempty, o.compact_left, o.U, o.open_patch, o.patch_compact⟩
def rightWindow : NonlinearChartMeasure.Window :=
  ⟨o.rightChart, o.right_smooth, o.right_inverse, o.K, o.compact, o.nonempty, o.compact_right, o.U, o.open_patch, o.patch_compact⟩

def leftMap : OneFormH1Space.Space (rank := rank) (patches i).U →L[ℝ]
    Lp (CoefficientFiber rank) 2 (domainMeasure o.U) := by
  letI := o.frame_mem
  exact (BundleFrameLpTransport.transport (frames i) o.frame o.leftWindow (chartAt Domain o.center).symm
    o.left_base o.left_frame_domain (Measure.restrict_mono o.left_image le_rfl)).comp (OneFormH1Space.value (patches i).U)

def rightMap : OneFormH1Space.Space (rank := rank) (patches j).U →L[ℝ]
    Lp (CoefficientFiber rank) 2 (domainMeasure o.U) := by
  letI := o.frame_mem
  exact (BundleFrameLpTransport.transport (frames j) o.frame o.rightWindow (chartAt Domain o.center).symm
    o.right_base o.right_frame_domain (Measure.restrict_mono o.right_image le_rfl)).comp (OneFormH1Space.value (patches j).U)

end Overlap

abbrev Keys := Σ i : ι, Σ j : ι, Overlap centers patches frames i j
abbrev Local (i : ι) : Type _ := OneFormH1Space.Space (rank := rank) (patches i).U
abbrev Shared (k : Keys centers patches frames) : Type _ := Lp (CoefficientFiber rank) 2 (domainMeasure k.2.2.U)

abbrev Space : Type _ := CompatibleHilbertAtlas.Space (Local (rank := rank) centers patches) (Shared centers patches frames)
  (fun k : Keys centers patches frames => k.1) (fun k => k.2.1) (fun k => k.2.2.leftMap) (fun k => k.2.2.rightMap)

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem complete : CompleteSpace (Space centers patches frames) := by infer_instance

def localValue (i : ι) : Space centers patches frames →L[ℝ] Local (rank := rank) centers patches i :=
  CompatibleHilbertAtlas.localValue _ _ _ _ _ _ i

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem overlap (z : Space centers patches frames) (i j : ι) (o : Overlap centers patches frames i j) :
    o.leftMap (localValue centers patches frames i z) = o.rightMap (localValue centers patches frames j z) :=
  CompatibleHilbertAtlas.overlap _ _ _ _ _ _ z ⟨i, j, o⟩

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem norm_sq (z : Space centers patches frames) :
    ‖z‖ ^ 2 = ∑ i : ι, ‖localValue centers patches frames i z‖ ^ 2 := CompatibleHilbertAtlas.norm_sq _ _ _ _ _ _ z

end
end YangMillsUniqueness.Geometry.BundleAtlasH1Space
