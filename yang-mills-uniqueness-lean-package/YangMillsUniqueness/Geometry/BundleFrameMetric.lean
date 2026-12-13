import YangMillsUniqueness.Geometry.BundleFrameLpTransport
import YangMillsUniqueness.Geometry.BundleFlatDerivative
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! A genuine positive fiber metric from actual orthogonal bundle transitions.
The metric uses one valid frame at each point; orthogonality proves that
every valid frame gives exactly the same bilinear form. -/

namespace YangMillsUniqueness.Geometry.BundleFrameMetric
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  {ι : Type*} (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ i, MemTrivializationAtlas (frames i)]

def OrthogonalChanges : Prop := ∀ i j (x : M), x ∈ (frames i).baseSet ∩ (frames j).baseSet →
  ∀ u v : MatrixFiber rank, inner ℝ ((frames i).coordChangeL ℝ (frames j) x u)
    ((frames i).coordChangeL ℝ (frames j) x v) = inner ℝ u v

variable (hcover : ∀ x : M, ∃ i, x ∈ (frames i).baseSet)

def index (x : M) : ι := Classical.choose (hcover x)

omit [ChartedSpace Domain M] [∀ x, NormedSpace ℝ (E x)] [VectorBundle ℝ (MatrixFiber rank) E]
  [∀ i, MemTrivializationAtlas (frames i)] [∀ x, NormedAddCommGroup (E x)]
  [FiberBundle (MatrixFiber rank) E] in
theorem index_mem (x : M) : x ∈ (frames (index frames hcover x)).baseSet :=
  Classical.choose_spec (hcover x)

def form (x : M) : E x →L[ℝ] E x →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp ((frames (index frames hcover x)).continuousLinearMapAt ℝ x)
    ((frames (index frames hcover x)).continuousLinearMapAt ℝ x)

omit [ChartedSpace Domain M] in
@[simp] theorem form_apply (x : M) (u v : E x) :
    form frames hcover x u v = inner ℝ
      ((frames (index frames hcover x)).continuousLinearMapAt ℝ x u)
      ((frames (index frames hcover x)).continuousLinearMapAt ℝ x v) := by
  simp only [form, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]

variable (horth : OrthogonalChanges frames)

include horth in
omit [ChartedSpace Domain M] in
theorem form_in_frame (i : ι) {x : M} (hx : x ∈ (frames i).baseSet) (u v : E x) :
    form frames hcover x u v = inner ℝ ((frames i).continuousLinearMapAt ℝ x u)
      ((frames i).continuousLinearMapAt ℝ x v) := by
  have hk := index_mem frames hcover x
  have h := horth (index frames hcover x) i x ⟨hk,hx⟩
    ((frames (index frames hcover x)).continuousLinearMapAt ℝ x u)
    ((frames (index frames hcover x)).continuousLinearMapAt ℝ x v)
  rw [BundleFrameLpTransport.frame_coordinate _ _ ⟨hk,hx⟩,
    BundleFrameLpTransport.frame_coordinate _ _ ⟨hk,hx⟩] at h
  exact h.symm

omit [ChartedSpace Domain M] in
theorem symm (x : M) (u v : E x) : form frames hcover x u v = form frames hcover x v u :=
  by simp only [form_apply]; exact real_inner_comm _ _

omit [ChartedSpace Domain M] in
theorem nonneg (x : M) (u : E x) : 0 ≤ form frames hcover x u u := by
  simp only [form_apply]
  exact real_inner_self_nonneg

omit [ChartedSpace Domain M] in
theorem pos (x : M) (u : E x) (hu : u ≠ 0) : 0 < form frames hcover x u u := by
  rw [form_apply]
  apply real_inner_self_pos.mpr
  intro hz
  have h := congrArg ((frames (index frames hcover x)).symmL ℝ x) hz
  rw [(frames (index frames hcover x)).symmL_continuousLinearMapAt (index_mem frames hcover x), map_zero] at h
  exact hu h

variable [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]

include horth in
theorem smooth_pair {s t : ∀ x, E x}
    (hs : BundleFlatDerivative.Smooth (rank := rank) s) (ht : BundleFlatDerivative.Smooth (rank := rank) t) :
    ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (fun x => form frames hcover x (s x) (t x)) := by
  intro x
  let i := index frames hcover x
  have hi := index_mem frames hcover x
  have hc := ((innerSL ℝ).contDiff.comp_contMDiffAt
    (BundleFlatDerivative.coordinates_smoothAt (frames i) hs hi)).clm_apply
      (BundleFlatDerivative.coordinates_smoothAt (frames i) ht hi)
  apply hc.congr_of_eventuallyEq
  filter_upwards [(frames i).open_baseSet.mem_nhds hi] with y hy
  exact form_in_frame frames hcover horth i hy (s y) (t y)

end
end YangMillsUniqueness.Geometry.BundleFrameMetric
