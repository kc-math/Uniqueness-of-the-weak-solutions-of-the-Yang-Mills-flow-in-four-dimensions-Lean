import YangMillsUniqueness.Geometry.MetricSmoothOrbitLocalEquation
import YangMillsUniqueness.Gauge.CompactLocalSmoothConnection

/-! Construct global smooth coordinate representatives from a locally
smooth fixed rough image on a neighborhood of the actual compact patch.
The same fixed cutoff works at every positive time. Curvature is then
identified for the actual admitted geometric connection. -/

namespace YangMillsUniqueness.Geometry.CompactRoughFrameSmoothImage
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial Gauge
open WeakCoulombAlignment WeakExterior ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c)
  (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, S x ∈ G.carrier)

theorem exists_extended_image {T : ℝ} (A : ℝ → Connection G c)
    {V : Set Domain} (hV : IsOpen V) (hKV : (CompactBundleCover.patches i).K ⊆ V)
    (B : ℝ → MatrixConnection rank)
    (hB : ∀ t ∈ Ioo 0 T, ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => B t x j) V)
    (hLie : ∀ t ∈ Ioo 0 T, ∀ x ∈ V, ∀ j, B t x j ∈ G.lie)
    (hImage : ∀ t ∈ Ioo 0 T, MetricRoughGaugeLocalEquation.localConnection G c i S D hG
      (CocycleFiniteCurvatureHilbert.coefficient G c (A t)) =ᵐ[domainMeasure (CompactBundleCover.patches i).U]
        SmoothConnectionGauge.valueField (B t)) :
    ∃ (E : ℝ → MatrixConnection rank)
      (hE : ∀ t ∈ Ioo 0 T, ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun x => E t x j)),
      (∀ t ∈ Ioo 0 T, ∀ x j, E t x j ∈ G.lie) ∧
      (∀ (t : ℝ) (ht : t ∈ Ioo 0 T), MetricRoughGaugeLocalEquation.localConnection G c i S D hG
        (CocycleFiniteCurvatureHilbert.coefficient G c (A t))=
        CompactOpenSmoothConnection.value (CompactBundleCover.patches i).open_patch
          (RoughFrameGeometricRealization.compact_closure (CompactBundleCover.patches i)) (E t) (hE t ht)) ∧
      (∀ t x, x ∈ (CompactBundleCover.patches i).U → ∀ j k,
        CoordinateCurvature.curvature (E t) x j k=CoordinateCurvature.curvature (B t) x j k) := by
  let s := CompactBundleCover.patches i
  let E := fun t => CompactPatchSmoothExtension.extend s.compact hV hKV (B t)
  have hE (t : ℝ) (ht : t ∈ Ioo 0 T) := CompactPatchSmoothExtension.extend_smooth s.compact hV hKV (B t) (hB t ht)
  refine ⟨E,hE,?_,?_,?_⟩
  · intro t ht x j
    exact CompactPatchSmoothExtension.extend_lie s.compact hV hKV G (B t) (hLie t ht) x j
  · intro t ht
    have he := CompactLocalSmoothConnection.value_ae s.open_patch s.compact s.patch_compact hV hKV (B t) (hB t ht)
    exact Lp.ext ((hImage t ht).trans he.symm)
  · intro t x hx j k
    exact CompactPatchSmoothExtension.curvature_eq_on s.compact hV hKV s.open_patch s.patch_compact (B t) hx j k

theorem local_curvature_ae (A : Connection G c)
    (hw : WeakGradient (CompactBundleCover.patches i).U S D)
    {V : Set Domain} (hV : IsOpen V) (hKV : (CompactBundleCover.patches i).K ⊆ V)
    (B : MatrixConnection rank) (hB : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => B x j) V)
    (hImage : MetricRoughGaugeLocalEquation.localConnection G c i S D hG
      (CocycleFiniteCurvatureHilbert.coefficient G c A) =ᵐ[domainMeasure (CompactBundleCover.patches i).U]
        SmoothConnectionGauge.valueField B) :
    MetricRoughGaugeLocalEquation.localCurvature G c i S hG (CocycleFiniteCurvatureHilbert.curvature G c A) =ᵐ[
      domainMeasure (CompactBundleCover.patches i).U] SmoothConnectionGauge.curvatureField B := by
  let s := CompactBundleCover.patches i
  have hClass : MetricRoughGaugeLocalEquation.localConnection G c i S D hG
      (CocycleFiniteCurvatureHilbert.coefficient G c A)=CompactLocalSmoothConnection.value
        s.open_patch s.compact s.patch_compact hV hKV B hB :=
    Lp.ext (hImage.trans (CompactLocalSmoothConnection.value_ae s.open_patch s.compact s.patch_compact hV hKV B hB).symm)
  have he := RoughFrameGeometricRealization.local_curvature_of_smooth_image G c i S D hG A hw
    (CompactPatchSmoothExtension.extend s.compact hV hKV B)
    (CompactPatchSmoothExtension.extend_smooth s.compact hV hKV B hB) hClass
  rw [he]
  exact CompactLocalSmoothConnection.curvature_ae s.open_patch s.compact s.patch_compact hV hKV B hB

end
end YangMillsUniqueness.Geometry.CompactRoughFrameSmoothImage
