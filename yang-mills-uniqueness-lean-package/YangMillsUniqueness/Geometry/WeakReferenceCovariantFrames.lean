import YangMillsUniqueness.Geometry.CompactReferenceFrameCovariance
import YangMillsUniqueness.Geometry.WeakReferenceCovariantComponents

/-!
# Full local weak reference derivative is covariant under smooth frames

The spatial Christoffel correction commutes with target-frame actions.
Together with the derived affine reference law this proves covariance
of D-Gamma+B on the complete weak H1 space, as an actual operator identity.
-/

namespace YangMillsUniqueness.Geometry.WeakReferenceCovariantFrames
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (e f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [MemTrivializationAtlas e] [MemTrivializationAtlas f] (p : M)
  (s : Patch p) (hK : MapsTo (chartAt Domain p).symm s.K (e.baseSet ∩ f.baseSet))

omit [T2Space M] [CompactSpace M] in
theorem christoffel_covariance (z : OneFormH1Space.Space (rank := rank) s.U) :
    IntrinsicH1Space.christoffel s (OneFormH1Space.value s.U (SmoothBundleFrame.equivalence e f p s hK z)) =
      CompactReferenceFrameCovariance.tensorL e f p s hK
        (IntrinsicH1Space.christoffel s (OneFormH1Space.value s.U z)) := by
  apply Lp.ext
  filter_upwards [WeakReferenceCovariantComponents.christoffel_ae s
      (OneFormH1Space.value s.U (SmoothBundleFrame.equivalence e f p s hK z)),
    WeakReferenceCovariantComponents.christoffel_ae s (OneFormH1Space.value s.U z),
    SmoothBundleFrame.value_ae e f p s hK z,
    CompactReferenceFrameCovariance.tensorL_ae e f p s hK
      (IntrinsicH1Space.christoffel s (OneFormH1Space.value s.U z))] with y hf he ha ht
  apply PiLp.ext
  intro a
  apply PiLp.ext
  intro i
  rw [hf a i, ht a i, he a i, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [ha k, map_smul]

theorem covariant_operator_identity :
    (CompactReferenceWeakH1.covariant f p s (fun _ hy => (hK hy).2)).comp
      (SmoothBundleFrame.equivalence e f p s hK).toContinuousLinearMap =
    (CompactReferenceFrameCovariance.tensorL e f p s hK).comp
      (CompactReferenceWeakH1.covariant e p s (fun _ hy => (hK hy).1)) := by
  apply ContinuousLinearMap.ext
  intro z
  have hD := congrArg (fun L : OneFormH1Space.Space (rank := rank) s.U →L[ℝ]
      Lp (TensorFiber rank) 2 (domainMeasure s.U) => L z)
    (CompactReferenceFrameCovariance.targetDerivative_operator_identity e f p s hK)
  change CompactReferenceWeakH1.targetDerivative f p s (fun _ hy => (hK hy).2)
      (SmoothBundleFrame.equivalence e f p s hK z) =
    CompactReferenceFrameCovariance.tensorL e f p s hK
      (CompactReferenceWeakH1.targetDerivative e p s (fun _ hy => (hK hy).1) z) at hD
  change CompactReferenceWeakH1.covariant f p s (fun _ hy => (hK hy).2)
      (SmoothBundleFrame.equivalence e f p s hK z) =
    CompactReferenceFrameCovariance.tensorL e f p s hK
      (CompactReferenceWeakH1.covariant e p s (fun _ hy => (hK hy).1) z)
  rw [WeakReferenceCovariantComponents.covariant_eq_target_sub_christoffel,
    WeakReferenceCovariantComponents.covariant_eq_target_sub_christoffel, hD,
    christoffel_covariance e f p s hK z, map_sub]

theorem covariant_ae (z : OneFormH1Space.Space (rank := rank) s.U) :
    ∀ᵐ y ∂domainMeasure s.U, ∀ a i : Fin 4,
      CompactReferenceWeakH1.covariant f p s (fun _ hy => (hK hy).2)
        (SmoothBundleFrame.equivalence e f p s hK z) y a i =
      SmoothBundleFrame.field e f p y
        (CompactReferenceWeakH1.covariant e p s (fun _ hy => (hK hy).1) z y a i) := by
  have he := congrArg (fun L : OneFormH1Space.Space (rank := rank) s.U →L[ℝ]
      Lp (TensorFiber rank) 2 (domainMeasure s.U) => L z) (covariant_operator_identity e f p s hK)
  change CompactReferenceWeakH1.covariant f p s (fun _ hy => (hK hy).2)
      (SmoothBundleFrame.equivalence e f p s hK z) =
    CompactReferenceFrameCovariance.tensorL e f p s hK
      (CompactReferenceWeakH1.covariant e p s (fun _ hy => (hK hy).1) z) at he
  rw [he]
  exact CompactReferenceFrameCovariance.tensorL_ae e f p s hK _

end
end YangMillsUniqueness.Geometry.WeakReferenceCovariantFrames
