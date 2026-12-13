import YangMillsUniqueness.Geometry.BundleAtlasH1Space
import YangMillsUniqueness.Geometry.BundleOverlapRegion
import YangMillsUniqueness.Geometry.BundleChartWeakH1

/-! Each admitted geometric overlap has actual C2 regularity, inherited
from the smooth manifold transition. Its H1 maps agree on compatible atlas data. -/

namespace YangMillsUniqueness.Geometry.BundleOverlapWeakH1
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch ManifoldSobolevChart BundleAtlasH1Space
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  {ι : Type*} [Fintype ι] {centers : ι → M} {patches : ∀ i, Patch (centers i)}
  {frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)}
  [∀ i, MemTrivializationAtlas (frames i)]
  {i j : ι} (o : Overlap centers patches frames i j)

def leftWindow2 : C2ChartCoefficients.Window2 where
  toWindow := o.leftWindow
  smooth_two := (((transition_smooth o.center (centers i)).of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).mono o.left_source).congr o.left_agrees

def rightWindow2 : C2ChartCoefficients.Window2 where
  toWindow := o.rightWindow
  smooth_two := (((transition_smooth o.center (centers j)).of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).mono o.right_source).congr o.right_agrees

local instance : IsFiniteMeasure (domainMeasure o.U) := o.leftWindow.source_finite
local instance : MemTrivializationAtlas o.frame := o.frame_mem

variable [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]

def leftMap : OneFormH1Space.Space (rank := rank) (patches i).U →L[ℝ] OneFormH1Space.Space (rank := rank) o.U :=
  BundleChartWeakH1.map (frames i) o.frame o.center (centers i) (patches i) (leftWindow2 o)
    (BundleOverlapRegion.patch o).compact_target (fun _ hy => o.left_frame_domain (o.compact_left hy)) o.left_image

def rightMap : OneFormH1Space.Space (rank := rank) (patches j).U →L[ℝ] OneFormH1Space.Space (rank := rank) o.U :=
  BundleChartWeakH1.map (frames j) o.frame o.center (centers j) (patches j) (rightWindow2 o)
    (BundleOverlapRegion.patch o).compact_target (fun _ hy => o.right_frame_domain (o.compact_right hy)) o.right_image

omit [RiemannianBundle (fun x : M => TangentSpace I x)] [Fintype ι] in
theorem left_value (z : OneFormH1Space.Space (rank := rank) (patches i).U) :
    OneFormH1Space.value o.U (leftMap o z) = o.leftMap z :=
  BundleChartWeakH1.value_eq_transport (frames i) o.frame o.center (centers i) (patches i) (leftWindow2 o)
    (BundleOverlapRegion.patch o).compact_target (fun _ hy => o.left_frame_domain (o.compact_left hy)) o.left_image
    o.left_base o.left_frame_domain z

omit [RiemannianBundle (fun x : M => TangentSpace I x)] [Fintype ι] in
theorem right_value (z : OneFormH1Space.Space (rank := rank) (patches j).U) :
    OneFormH1Space.value o.U (rightMap o z) = o.rightMap z :=
  BundleChartWeakH1.value_eq_transport (frames j) o.frame o.center (centers j) (patches j) (rightWindow2 o)
    (BundleOverlapRegion.patch o).compact_target (fun _ hy => o.right_frame_domain (o.compact_right hy)) o.right_image
    o.right_base o.right_frame_domain z

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem compatibility (z : Space centers patches frames) :
    leftMap o (localValue centers patches frames i z) = rightMap o (localValue centers patches frames j z) := by
  apply OneFormH1Space.value_injective o.U o.open_patch
  rw [left_value, right_value]
  exact BundleAtlasH1Space.overlap centers patches frames z i j o

end
end YangMillsUniqueness.Geometry.BundleOverlapWeakH1
