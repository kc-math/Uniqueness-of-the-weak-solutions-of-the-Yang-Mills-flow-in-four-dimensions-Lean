import YangMillsUniqueness.Geometry.MetricRoughGaugeLocalEquation
import YangMillsUniqueness.Gauge.OpenGaugeLieConnection
import YangMillsUniqueness.Gauge.OpenSmoothOrbitCurvature

/-! The actual geometric rough-frame connection and tensor are
proper-Lie-valued. For an admitted finite-curvature connection with an
actual smooth representative, the transformed tensor is identified with
the curvature of that representative; no extra physical curvature
equation or physical H1 premise is supplied. -/

namespace YangMillsUniqueness.Geometry.RoughFrameGeometricRealization
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial Gauge
open WeakCoulombAlignment WeakExterior ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem compact_closure {p : M} (s : IntrinsicMetricPatch.Patch p) : IsCompact (closure s.U) :=
  s.compact.of_isClosed_subset isClosed_closure (closure_minimal s.patch_compact s.compact.isClosed)

variable {rank : ℕ} [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c)

theorem physical_connection_mem_lie (a : Coefficient G c) :
    ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, ∀ j,
      GeometricLocalConnection.connection G c i a x j ∈ G.lie := by
  filter_upwards [GeometricLocalConnection.connection_ae G c i a,
    BundleFiniteCurvatureConnection.localConnection_lie G (CocycleCanonicalFrames.frameData G c) i
      ((CocycleIntrinsicL2Space.equivalence G c).symm a)] with x he hl
  rw [he]
  exact hl

variable (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, S x ∈ G.carrier)

theorem local_connection_mem_lie (hw : WeakGradient (CompactBundleCover.patches i).U S D)
    (a : Coefficient G c) :
    ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, ∀ j,
      MetricRoughGaugeLocalEquation.localConnection G c i S D hG a x j ∈ G.lie :=
  OpenGaugeLieConnection.preimage_mem_lie G (CompactBundleCover.patches i).open_patch S D hw hG
    (hG.mono fun x hx => G.orthogonal (S x) hx) _ (physical_connection_mem_lie G c i a)

omit [T2Space M] in
theorem local_curvature_mem_lie (F : Curvature G c) :
    ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, ∀ j k,
      MetricRoughGaugeLocalEquation.localCurvature G c i S hG F x j k ∈ G.lie := by
  let hS := hG.mono fun x hx => G.orthogonal (S x) hx
  filter_upwards [TensorCurvatureTransfer.conjugate_ae (FixedOrthogonalConjugationInverse.inverseValue S)
      (CocycleIntrinsicTwoFormL2Space.localValue G c i F)
      (FixedOrthogonalConjugationInverse.inverse_orthogonal S hS),
    FixedOrthogonalConjugationInverse.inverseValue_ae S,
    CocycleIntrinsicTwoFormL2Space.localValue_ae_lie G c F i,hG] with x he ht hl hg
  intro j k
  change MetricRoughGaugeLocalEquation.localCurvature G c i S hG F x=_ at he
  rw [he,TensorCurvatureTransfer.action_apply,ht,MatrixFiber.transpose_transpose]
  exact G.conjugate_mem hg (hl j k)

theorem local_curvature_of_smooth_image
    (A : Connection G c) (hw : WeakGradient (CompactBundleCover.patches i).U S D)
    (B : MatrixConnection rank) (hB : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x j))
    (hImage : MetricRoughGaugeLocalEquation.localConnection G c i S D hG
      (CocycleFiniteCurvatureHilbert.coefficient G c A) =
      CompactOpenSmoothConnection.value (CompactBundleCover.patches i).open_patch
        (compact_closure (CompactBundleCover.patches i)) B hB) :
    MetricRoughGaugeLocalEquation.localCurvature G c i S hG (CocycleFiniteCurvatureHilbert.curvature G c A) =
      CompactOpenSmoothConnection.curvature (CompactBundleCover.patches i).open_patch
        (compact_closure (CompactBundleCover.patches i)) B hB := by
  have he := GeometricLocalConnection.connection_ae G c i (CocycleFiniteCurvatureHilbert.coefficient G c A)
  simp only [CocycleFiniteCurvatureHilbert.coefficient] at he
  have hF := (CocycleFiniteCurvatureHilbert.weak_curvature G c A i).congr he.symm (EventuallyEq.rfl)
  exact OpenSmoothOrbitCurvature.transformed_curvature_identified (CompactBundleCover.patches i).open_patch
    (compact_closure (CompactBundleCover.patches i)) _ _ hF S D hw
    (hG.mono fun x hx => G.orthogonal (S x) hx) B hB hImage

end
end YangMillsUniqueness.Geometry.RoughFrameGeometricRealization
