import YangMillsUniqueness.Geometry.NormalizedInteriorTransitionWindow
import YangMillsUniqueness.Spatial.LocalChartCompactTestCovariance
import YangMillsUniqueness.Geometry.GeometricTemporalMetricSpatialEquation

/-! Every compact smooth scalar-times-Lie-covector test in an actual
interior normalized window gives a genuine physical compact smooth test.
The SAME temporal metric flow equation holds on one common time set,
before choosing the scalar test or Lie covector. Values, the full spatial
derivative and the covariant exterior tensor recover the original test. -/

namespace YangMillsUniqueness.Geometry.GeometricNormalizedCompactTests
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open MetricPatchWeakPairing MetricPatchCovariantPairing GeometricTemporalBallFields
open LocalChartCompactTestLp
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (O : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
  {q : M} (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r)
local notation "w" => NormalizedChartTransitionWindow.window (NormalizedInteriorTransitionWindow.inner d)
local notation "hi" => NormalizedChartTransitionWindow.inverse_smooth (CompactBundleCover.centers i) q

def testExpression (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ⊆(w).U) (v : CoefficientFiber rank) (t : ℝ) : ℝ :=
  onePair (GeometricBallSmoothEquation.patch G c i hBU) (forcing G c i hBU u O t)
      (sourceValue w hi (c := b) (r := r) φ hφ hc hs v 2)+
    curvaturePair (GeometricBallSmoothEquation.patch G c i hBU) (nodeAt G c i hBU u O t).connection.curvature
      (sourceDerivative w hi (c := b) (r := r) φ hφ hc hs v) (nodeAt G c i hBU u O t).connection.two
      (sourceValue w hi (c := b) (r := r) φ hφ hc hs v (⊤ : ℝ≥0∞))

theorem ae_all_tests : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    ∀ (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ⊆(w).U) (v : CoefficientFiber rank),
      (∀ a,v a∈G.lie) → testExpression G c i hBU u O d φ hφ hc hs v t=0 := by
  filter_upwards [GeometricTemporalMetricSpatialEquation.ae_spatial_equation G c i hBU u O
    (NormalizedInteriorTransitionWindow.compact_image d) (NormalizedInteriorTransitionWindow.compact_image_subset d)] with t ht
  intro φ hφ hc hs v hv
  change GeometricTemporalMetricSpatialEquation.testExpression G c i hBU u O
    (LocalChartCompactOneForm.field (w).chart φ v) (smooth_component w hi φ hφ hc hs v)
      (compact_support w φ hc hs v) t=0
  apply ht
  · exact (LocalChartCompactOneForm.support_subset (w).chart φ hc (hs.trans (w).patch_source) v).trans
      (image_mono (hs.trans (w).patch_compact))
  · exact LocalChartCompactOneForm.mem_lie (w).chart G φ v hv

theorem ae_all_tests_with_recovery : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    ∀ (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ⊆(w).U) (v : CoefficientFiber rank), (∀ a,v a∈G.lie) →
      testExpression G c i hBU u O d φ hφ hc hs v t=0 ∧
      C2ChartOneForm.valueL w (NormalizedChartTransitionWindow.window_image (NormalizedInteriorTransitionWindow.inner d))
        2 (by norm_num) (sourceValue w hi (c := b) (r := r) φ hφ hc hs v 2)=targetValue w φ hφ hc v 2 ∧
      C2ChartOneForm.gradient w (NormalizedChartTransitionWindow.window_image (NormalizedInteriorTransitionWindow.inner d))
        (sourceValue w hi (c := b) (r := r) φ hφ hc hs v 2)
        (sourceDerivative w hi (c := b) (r := r) φ hφ hc hs v)=targetDerivative w φ hφ hc v ∧
      C2ChartCovariantTensor.bounded w (NormalizedChartTransitionWindow.window_image (NormalizedInteriorTransitionWindow.inner d))
        (sourceValue w hi (c := b) (r := r) φ hφ hc hs v (⊤ : ℝ≥0∞))=targetValue w φ hφ hc v (⊤ : ℝ≥0∞) ∧
      BoundedTestCovariantTensor.full (w).sourceMeasure (targetDerivative w φ hφ hc v)
        (C2ChartOneForm.valueL w (NormalizedChartTransitionWindow.window_image (NormalizedInteriorTransitionWindow.inner d))
          2 (by norm_num) (nodeAt G c i hBU u O t).connection.two) (targetValue w φ hφ hc v (⊤ : ℝ≥0∞)) =
      C2ChartOneForm.principalPull w (NormalizedChartTransitionWindow.window_image (NormalizedInteriorTransitionWindow.inner d))
        (BoundedTestCovariantTensor.full (domainMeasure (ball b r)) (sourceDerivative w hi (c := b) (r := r) φ hφ hc hs v)
          (nodeAt G c i hBU u O t).connection.two (sourceValue w hi (c := b) (r := r) φ hφ hc hs v (⊤ : ℝ≥0∞))) := by
  filter_upwards [ae_all_tests G c i hBU u O d] with t ht
  intro φ hφ hc hs v hv
  refine ⟨ht φ hφ hc hs v hv,?_,?_,?_,?_⟩
  · exact value_roundtrip w hi (NormalizedChartTransitionWindow.window_image (NormalizedInteriorTransitionWindow.inner d)) φ hφ hc hs v 2 (by norm_num)
  · exact gradient_roundtrip w hi (NormalizedChartTransitionWindow.window_image (NormalizedInteriorTransitionWindow.inner d)) φ hφ hc hs v
  · exact bounded_roundtrip w hi (NormalizedChartTransitionWindow.window_image (NormalizedInteriorTransitionWindow.inner d)) φ hφ hc hs v
  · exact LocalChartCompactTestCovariance.covariant_roundtrip w hi
      (NormalizedChartTransitionWindow.window_image (NormalizedInteriorTransitionWindow.inner d)) φ hφ hc hs v _

end
end YangMillsUniqueness.Geometry.GeometricNormalizedCompactTests
