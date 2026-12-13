import YangMillsUniqueness.Geometry.BundleTwoTensorLpTransport
import YangMillsUniqueness.Geometry.BundleOverlapWeakH1
import YangMillsUniqueness.Geometry.CompactBundleCover

/-! A complete coefficient Hilbert space of actual L2 bundle covariant
two-tensors. Every geometric chart/frame overlap is imposed as a closed
kernel. The alternating two-form condition is another closed subspace.
No spatial derivative, curvature polynomial or PDE is assumed. -/

namespace YangMillsUniqueness.Geometry.BundleAtlasL2TensorSpace
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  {ι : Type*} [Fintype ι] (centers : ι → M) (patches : ∀ i, Patch (centers i))
  (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ i, MemTrivializationAtlas (frames i)]

abbrev Local (i : ι) : Type _ := Lp (TensorFiber rank) 2 (domainMeasure (patches i).U)
abbrev Keys := BundleAtlasH1Space.Keys centers patches frames
abbrev Shared (k : Keys centers patches frames) : Type _ := Lp (TensorFiber rank) 2 (domainMeasure k.2.2.U)

def leftMap (k : Keys centers patches frames) : Local (rank := rank) centers patches k.1 →L[ℝ] Shared centers patches frames k := by
  let o := k.2.2
  letI := o.frame_mem
  exact BundleTwoTensorLpTransport.transport (frames k.1) o.frame (BundleOverlapWeakH1.leftWindow2 o)
    (chartAt Domain o.center).symm o.left_base o.left_frame_domain (Measure.restrict_mono o.left_image le_rfl)

def rightMap (k : Keys centers patches frames) : Local (rank := rank) centers patches k.2.1 →L[ℝ] Shared centers patches frames k := by
  let o := k.2.2
  letI := o.frame_mem
  exact BundleTwoTensorLpTransport.transport (frames k.2.1) o.frame (BundleOverlapWeakH1.rightWindow2 o)
    (chartAt Domain o.center).symm o.right_base o.right_frame_domain (Measure.restrict_mono o.right_image le_rfl)

def compatible : Submodule ℝ (PiLp 2 (Local (rank := rank) centers patches)) :=
  CompatibleHilbertAtlas.compatible (Local (rank := rank) centers patches) (Shared centers patches frames)
    (fun k : Keys centers patches frames => k.1) (fun k => k.2.1)
    (leftMap centers patches frames) (rightMap centers patches frames)

abbrev Space : Type _ := compatible centers patches frames

theorem compatible_isClosed : IsClosed (compatible centers patches frames : Set (PiLp 2 (Local (rank := rank) centers patches))) :=
  CompatibleHilbertAtlas.compatible_isClosed _ _ _ _ _ _

instance completeSpace : CompleteSpace (Space centers patches frames) :=
  (compatible_isClosed centers patches frames).completeSpace_coe

def localValue (i : ι) : Space centers patches frames →L[ℝ] Local (rank := rank) centers patches i :=
  CompatibleHilbertAtlas.localValue _ _ _ _ _ _ i

theorem norm_localValue_le (i : ι) (z : Space centers patches frames) :
    ‖localValue centers patches frames i z‖≤‖z‖ := PiLp.norm_apply_le z.val i

theorem overlap (z : Space centers patches frames) (k : Keys centers patches frames) :
    leftMap centers patches frames k (localValue centers patches frames k.1 z)=
      rightMap centers patches frames k (localValue centers patches frames k.2.1 z) :=
  CompatibleHilbertAtlas.overlap _ _ _ _ _ _ z k

theorem norm_sq (z : Space centers patches frames) :
    ‖z‖^2=∑ i : ι, ‖localValue centers patches frames i z‖^2 :=
  CompatibleHilbertAtlas.norm_sq _ _ _ _ _ _ z

theorem ext {z w : Space centers patches frames}
    (h : ∀ i, localValue centers patches frames i z=localValue centers patches frames i w) : z=w := by
  apply Subtype.ext
  exact PiLp.ext h

/-- A bounded restriction to any actual relatively compact overlap
window, retaining both tangent slots and the target-frame change. -/
def restrictOverlap (i j : ι) (o : BundleAtlasH1Space.Overlap centers patches frames i j) :
    Space centers patches frames →L[ℝ] Lp (TensorFiber rank) 2 (domainMeasure o.U) :=
  (leftMap centers patches frames ⟨i,j,o⟩).comp (localValue centers patches frames i)

theorem restrictOverlap_eq (i j : ι) (o : BundleAtlasH1Space.Overlap centers patches frames i j)
    (z : Space centers patches frames) : restrictOverlap centers patches frames i j o z=
      rightMap centers patches frames ⟨i,j,o⟩ (localValue centers patches frames j z) :=
  overlap centers patches frames z ⟨i,j,o⟩

def entry (i : ι) (a b : Fin 4) : Space centers patches frames →L[ℝ]
    Lp (MatrixFiber rank) 2 (domainMeasure (patches i).U) :=
  (((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) b).comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) a)).compLpL 2
      (domainMeasure (patches i).U)).comp (localValue centers patches frames i)

theorem entry_ae (i : ι) (a b : Fin 4) (z : Space centers patches frames) :
    entry centers patches frames i a b z =ᵐ[domainMeasure (patches i).U]
      fun y => localValue centers patches frames i z y a b :=
  ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) b).comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) a)).coeFn_compLpL _

def skew : Submodule ℝ (Space centers patches frames) :=
  ⨅ i : ι, ⨅ a : Fin 4, ⨅ b : Fin 4,
    LinearMap.ker (entry centers patches frames i a b+entry centers patches frames i b a).toLinearMap

theorem skew_isClosed : IsClosed (skew centers patches frames : Set (Space centers patches frames)) := by
  simp only [skew,Submodule.coe_iInf]
  exact isClosed_iInter fun i => isClosed_iInter fun a => isClosed_iInter fun b =>
    ContinuousLinearMap.isClosed_ker _

abbrev TwoFormSpace : Type _ := skew centers patches frames

instance completeTwoFormSpace : CompleteSpace (TwoFormSpace centers patches frames) :=
  (skew_isClosed centers patches frames).completeSpace_coe

theorem twoForm_ext {z w : TwoFormSpace centers patches frames}
    (h : ∀ i, localValue centers patches frames i z.val=localValue centers patches frames i w.val) : z=w :=
  Subtype.ext (ext centers patches frames h)

theorem mem_skew_iff (z : Space centers patches frames) : z∈skew centers patches frames ↔
    ∀ i a b, entry centers patches frames i a b z= -entry centers patches frames i b a z := by
  simp only [skew,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe,add_apply,add_eq_zero_iff_eq_neg]

theorem skew_ae (z : TwoFormSpace centers patches frames) (i : ι) :
    ∀ᵐ y ∂domainMeasure (patches i).U, ∀ a b : Fin 4,
      localValue centers patches frames i z.val y a b= -localValue centers patches frames i z.val y b a := by
  have he := (mem_skew_iff centers patches frames z.val).mp z.property
  have hn (a b : Fin 4) : entry centers patches frames i a b z.val =ᵐ[domainMeasure (patches i).U]
      fun y => -entry centers patches frames i b a z.val y := by
    rw [he i a b]
    exact Lp.coeFn_neg _
  filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun b => hn a b)),
    ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun b => entry_ae centers patches frames i a b z.val))] with y hn he
  intro a b
  exact (he a b).symm.trans ((hn a b).trans (congrArg Neg.neg (he b a)))

section Compact
variable [CompactSpace M]

/-- The atlas and all its compact chart/frame domains are the actual
finite cover constructed from compactness of the base manifold. -/
abbrev compactSpace : Type _ := Space (CompactBundleCover.centers (rank := rank) (E := E))
  CompactBundleCover.patches CompactBundleCover.frames

abbrev compactTwoFormSpace : Type _ := TwoFormSpace (CompactBundleCover.centers (rank := rank) (E := E))
  CompactBundleCover.patches CompactBundleCover.frames

theorem compact_complete : CompleteSpace (compactSpace (rank := rank) (E := E)) := inferInstance
theorem compact_twoForm_complete : CompleteSpace (compactTwoFormSpace (rank := rank) (E := E)) := inferInstance

end Compact
end
end YangMillsUniqueness.Geometry.BundleAtlasL2TensorSpace
