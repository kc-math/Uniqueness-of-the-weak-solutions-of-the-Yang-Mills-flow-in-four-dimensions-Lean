import YangMillsUniqueness.Geometry.PartitionReferenceFrameChange
import YangMillsUniqueness.Geometry.CompactReferenceWeakH1

/-!
# Frame covariance of the constructed reference on completed weak graphs

The affine coefficient identity belongs to the actual compact partition
reference. Combined with the proved weak operator product rule it gives
covariance for every weak H1 graph element, without smooth approximation
or an assumed covariance contract. An exact bounded-operator identity
records the resulting action on the completed spaces.
-/

namespace YangMillsUniqueness.Geometry.CompactReferenceFrameCovariance
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (e f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [MemTrivializationAtlas e] [MemTrivializationAtlas f] (p : M)

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem affine {y : Domain} (hy : y ∈ SmoothBundleFrame.source e f p) (i : Fin 4) (u : MatrixFiber rank) :
    CompactReferenceWeakH1.coefficients f p y i (SmoothBundleFrame.field e f p y u) +
      SmoothOperatorWeakProduct.derivative (SmoothBundleFrame.field e f p) y i u =
      SmoothBundleFrame.field e f p y (CompactReferenceWeakH1.coefficients e p y i u) :=
  PartitionReferenceFrameChange.affine (CompactBundleCover.frames (rank := rank) (E := E))
    (CompactReferenceDerivative.partition (rank := rank) (E := E))
    (CompactReferenceDerivative.partition_frames (rank := rank) (E := E)) e f p hy i u

variable (s : Patch p) (hK : MapsTo (chartAt Domain p).symm s.K (e.baseSet ∩ f.baseSet))

def tensorL : Lp (TensorFiber rank) 2 (domainMeasure s.U) →L[ℝ] Lp (TensorFiber rank) 2 (domainMeasure s.U) :=
  SmoothOneFormMultiplier.principalL (SmoothBundleFrame.window e f p s hK)
    (SmoothBundleFrame.field e f p) (SmoothBundleFrame.field_smooth e f p)

omit [RiemannianBundle (fun x : M => TangentSpace I x)] [T2Space M] [CompactSpace M] in
theorem tensorL_ae (D : Lp (TensorFiber rank) 2 (domainMeasure s.U)) :
    ∀ᵐ y ∂domainMeasure s.U, ∀ a i : Fin 4, tensorL e f p s hK D y a i = SmoothBundleFrame.field e f p y (D y a i) := by
  filter_upwards [CompactChartOperator.multiply_ae (SmoothBundleFrame.window e f p s hK) _
    (OneFormOperatorActions.continuous_tensorL.comp_continuousOn (SmoothBundleFrame.field_smooth e f p).continuousOn) 2 D]
      with y hy
  intro a i
  exact congrArg (fun v : TensorFiber rank => v a i) hy

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem targetDerivative_covariance (z : OneFormH1Space.Space (rank := rank) s.U) :
    ∀ᵐ y ∂domainMeasure s.U, ∀ a i : Fin 4,
      CompactReferenceWeakH1.targetDerivative f p s (fun _ hy => (hK hy).2)
        (SmoothBundleFrame.equivalence e f p s hK z) y a i =
      SmoothBundleFrame.field e f p y
        (CompactReferenceWeakH1.targetDerivative e p s (fun _ hy => (hK hy).1) z y a i) := by
  let z' := SmoothBundleFrame.equivalence e f p s hK z
  filter_upwards [CompactReferenceWeakH1.targetDerivative_ae f p s (fun _ hy => (hK hy).2) z',
    CompactReferenceWeakH1.targetDerivative_ae e p s (fun _ hy => (hK hy).1) z,
    SmoothBundleFrame.derivative_ae e f p s hK z, SmoothBundleFrame.value_ae e f p s hK z,
    ae_restrict_mem s.open_patch.measurableSet] with y hf he hd ha hy
  intro a i
  rw [hf a i, show OneFormH1Space.derivative s.U z' y a i = _ from hd a i,
    show OneFormH1Space.value s.U z' y a = _ from ha a, he a i, map_add]
  have hB := affine e f p ((SmoothBundleFrame.window e f p s hK).patch_source hy) i (OneFormH1Space.value s.U z y a)
  calc
    _ = SmoothBundleFrame.field e f p y (OneFormH1Space.derivative s.U z y a i) +
      (CompactReferenceWeakH1.coefficients f p y i (SmoothBundleFrame.field e f p y (OneFormH1Space.value s.U z y a)) +
        SmoothOperatorWeakProduct.derivative (SmoothBundleFrame.field e f p) y i (OneFormH1Space.value s.U z y a)) := by abel
    _ = _ := by rw [hB]

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem targetDerivative_operator_identity :
    (CompactReferenceWeakH1.targetDerivative f p s (fun _ hy => (hK hy).2)).comp
      (SmoothBundleFrame.equivalence e f p s hK).toContinuousLinearMap =
    (tensorL e f p s hK).comp (CompactReferenceWeakH1.targetDerivative e p s (fun _ hy => (hK hy).1)) := by
  apply ContinuousLinearMap.ext
  intro z
  apply Lp.ext
  filter_upwards [targetDerivative_covariance e f p s hK z,
    tensorL_ae e f p s hK (CompactReferenceWeakH1.targetDerivative e p s (fun _ hy => (hK hy).1) z)] with y hc ht
  apply PiLp.ext
  intro a
  apply PiLp.ext
  intro i
  exact (hc a i).trans (ht a i).symm

end
end YangMillsUniqueness.Geometry.CompactReferenceFrameCovariance
