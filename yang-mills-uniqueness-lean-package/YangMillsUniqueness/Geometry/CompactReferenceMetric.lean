import YangMillsUniqueness.Geometry.FrameReferenceMetricCompatibility
import YangMillsUniqueness.Geometry.CompactReferenceDerivative
import YangMillsUniqueness.Geometry.LocalWeakReferenceTensor

/-! The actual compact reference metric and its intrinsic tensor densities.
Orthogonal changes are geometric frame data, not a metric-compatibility
contract. Compatibility of the constructed reference is proved from them. -/

namespace YangMillsUniqueness.Geometry.CompactReferenceMetric
noncomputable section
open Bundle Manifold Set Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]

set_option linter.defProp false in
def frameCover (x : M) : ∃ i : CompactBundleCover.indices (rank := rank) (E := E),
    x ∈ (CompactBundleCover.frames i).baseSet := by
  obtain ⟨i,hi⟩ := CompactBundleCover.covers (rank := rank) (E := E) x
  obtain ⟨y,hy,rfl⟩ := hi
  exact ⟨i,CompactBundleCover.frame_domain i hy⟩

abbrev OrthogonalChanges := BundleFrameMetric.OrthogonalChanges (CompactBundleCover.frames (rank := rank) (E := E))

def form (x : M) : E x →L[ℝ] E x →L[ℝ] ℝ :=
  BundleFrameMetric.form (CompactBundleCover.frames (rank := rank) (E := E)) frameCover x

omit [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem positive (x : M) (v : E x) (hv : v ≠ 0) : 0 < form (rank := rank) x v v :=
  BundleFrameMetric.pos _ _ x v hv

variable (horth : OrthogonalChanges (rank := rank) (E := E))

include horth in
omit [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem form_in_frame (i : CompactBundleCover.indices (rank := rank) (E := E)) {x : M}
    (hx : x ∈ (CompactBundleCover.frames i).baseSet) (v w : E x) :
    form (rank := rank) x v w = inner ℝ ((CompactBundleCover.frames i).continuousLinearMapAt ℝ x v)
      ((CompactBundleCover.frames i).continuousLinearMapAt ℝ x w) :=
  BundleFrameMetric.form_in_frame _ _ horth i hx v w

include horth in
theorem metric_compatible {s t : ∀ x, E x}
    (hs : BundleFlatDerivative.Smooth (rank := rank) s) (ht : BundleFlatDerivative.Smooth (rank := rank) t)
    (x : M) (v : TangentSpace I x) :
    ManifoldVectorDerivative.derivative (fun y => form (rank := rank) y (s y) (t y)) x v =
      form (rank := rank) x (CompactReferenceDerivative.derivative (rank := rank) s x v) (t x) +
        form (rank := rank) x (s x) (CompactReferenceDerivative.derivative (rank := rank) t x v) :=
  FrameReferenceMetricCompatibility.partition_compatible _ _ horth _
    (CompactReferenceDerivative.partition_frames (rank := rank) (E := E)) hs ht x v

variable [RiemannianBundle (fun x : M => TangentSpace I x)]

def oneDensity (A : ∀ x : M, TangentSpace I x →L[ℝ] E x) (x : M) : ℝ :=
  ∑ a : Fin 4, form (rank := rank) x (A x (orthonormalFrame x a)) (A x (orthonormalFrame x a))

def tensorDensity (B : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x) (x : M) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, form (rank := rank) x
    (B x (orthonormalFrame x a) (orthonormalFrame x b))
    (B x (orthonormalFrame x a) (orthonormalFrame x b))

omit [T2Space M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem oneDensity_congr {A C : ∀ x : M, TangentSpace I x →L[ℝ] E x} {x : M} (h : A x = C x) :
    oneDensity (rank := rank) A x = oneDensity (rank := rank) C x := by simp only [oneDensity, h]

omit [T2Space M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem tensorDensity_congr {B C : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x} {x : M}
    (h : B x = C x) : tensorDensity (rank := rank) B x = tensorDensity (rank := rank) C x := by
  simp only [tensorDensity, h]

omit [T2Space M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem oneDensity_nonneg (A : ∀ x : M, TangentSpace I x →L[ℝ] E x) (x : M) :
    0 ≤ oneDensity (rank := rank) A x :=
  Finset.sum_nonneg fun _ _ => BundleFrameMetric.nonneg _ _ _ _

omit [T2Space M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem tensorDensity_nonneg (B : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x) (x : M) :
    0 ≤ tensorDensity (rank := rank) B x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => BundleFrameMetric.nonneg _ _ _ _

include horth in
omit [T2Space M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem local_one_density (i : CompactBundleCover.indices (rank := rank) (E := E))
    (z : OneFormH1Space.Space (rank := rank) (CompactBundleCover.patches i).U) {y : Domain}
    (hy : y ∈ (CompactBundleCover.patches i).U) :
    oneDensity (rank := rank) (LocalBundleH1Space.representative (CompactBundleCover.frames i)
      (CompactBundleCover.patches i) z) ((chartAt Domain (CompactBundleCover.centers i)).symm y) =
      ManifoldIntrinsicEnergy.oneNormSq (CompactBundleCover.centers i) y
        (OneFormH1Space.value (CompactBundleCover.patches i).U z y) := by
  let s := CompactBundleCover.patches i
  let p := CompactBundleCover.centers i
  have hx := CompactBundleCover.frame_domain i hy
  simp only [oneDensity, form_in_frame horth i hx, real_inner_self_eq_norm_sq]
  rw [ManifoldIntrinsicEnergy.one_intrinsic p (s.patch_target hy) (orthonormalFrame _)]
  apply Finset.sum_congr rfl
  intro a _
  simp only [LocalBundleH1Space.representative, BundleOneFormCoordinates.lift, ContinuousLinearMap.comp_apply]
  rw [(CompactBundleCover.frames i).continuousLinearMapAt_symmL hx,
    (chartAt Domain (CompactBundleCover.centers i)).right_inv (s.patch_target hy)]

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

include horth in
theorem local_tensor_density (i : CompactBundleCover.indices (rank := rank) (E := E))
    (z : OneFormH1Space.Space (rank := rank) (CompactBundleCover.patches i).U) {y : Domain}
    (hy : y ∈ (CompactBundleCover.patches i).U) :
    tensorDensity (rank := rank) (LocalWeakReferenceTensor.representative (CompactBundleCover.frames i)
      (CompactBundleCover.patches i) (CompactBundleCover.pointPatch_frame i.val) z)
        ((chartAt Domain (CompactBundleCover.centers i)).symm y) =
      ManifoldIntrinsicEnergy.tensorNormSq (CompactBundleCover.centers i) y
        (fun a b => CompactReferenceWeakH1.covariant (CompactBundleCover.frames i) (CompactBundleCover.centers i)
          (CompactBundleCover.patches i) (CompactBundleCover.pointPatch_frame i.val) z y a b) := by
  simp only [tensorDensity, form_in_frame horth i (CompactBundleCover.frame_domain i hy), real_inner_self_eq_norm_sq]
  exact (LocalWeakReferenceTensor.coefficient_metric_energy (CompactBundleCover.frames i) (CompactBundleCover.patches i)
    (CompactBundleCover.pointPatch_frame i.val) z hy (orthonormalFrame _)).symm

end
end YangMillsUniqueness.Geometry.CompactReferenceMetric
