import YangMillsUniqueness.Geometry.NormalizedMetricLpPairingTransport
import YangMillsUniqueness.Geometry.GeometricNormalizedCompactTests

/-! The SAME geometric temporal flow satisfies the actual normalized
metric weak equation. Physical inverse-chart tests, genuine metric
pairing transport and actual covariant test recovery prove the equation;
both normalized integrands are integrable. No PDE transform is assumed. -/

namespace YangMillsUniqueness.Geometry.GeometricNormalizedMetricEquation
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open MetricPatchWeakPairing MetricPatchCovariantPairing LocalChartCompactTestLp
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  {q : M} (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r)
local notation "s" => GeometricBallSmoothEquation.patch G c i hBU
local notation "w" => NormalizedChartTransitionWindow.window (NormalizedInteriorTransitionWindow.inner d)
local notation "hi" => NormalizedChartTransitionWindow.inverse_smooth (CompactBundleCover.centers i) q
local notation "hw" => NormalizedChartTransitionWindow.window_image (NormalizedInteriorTransitionWindow.inner d)

variable (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
  (hs : tsupport φ⊆(NormalizedChartTransitionWindow.window (NormalizedInteriorTransitionWindow.inner d)).U)
  (v : CoefficientFiber rank)

def oneTerm (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) (y : Domain) : ℝ :=
  NormalizedMetricPointwisePairing.one (NormalizedChartMetric.metric q y)
    (C2ChartOneForm.valueL w hw 2 (by norm_num) Q y) (targetValue w φ hφ hc v 2 y)

def twoTerm (F : Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) (y : Domain) : ℝ :=
  NormalizedMetricPointwisePairing.two (NormalizedChartMetric.metric q y)
    (fun j l => C2ChartOneForm.principalPull w hw F y j l)
    (fun j l => BoundedTestCovariantTensor.full (w).sourceMeasure (targetDerivative w φ hφ hc v)
      (C2ChartOneForm.valueL w hw 2 (by norm_num) A) (targetValue w φ hφ hc v (⊤ : ℝ≥0∞)) y j l)

theorem one_pair (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) :
    onePair s Q (sourceValue w hi (c := b) (r := r) φ hφ hc hs v 2)=
      ∫ y,oneTerm G c i d φ hφ hc v Q y ∂(w).sourceMeasure := by
  have hz := LocalChartCompactTestCovariance.source_value_support w hi (c := b) (r := r) φ hφ hc hs v hs (Subset.rfl) 2
  have h := NormalizedMetricLpPairingTransport.one_pair_transport s (NormalizedInteriorTransitionWindow.inner d) hw
    Q (sourceValue w hi (c := b) (r := r) φ hφ hc hs v 2) hz
  change onePair s Q (sourceValue w hi (c := b) (r := r) φ hφ hc hs v 2)=
    ∫ y,NormalizedMetricPointwisePairing.one (NormalizedChartMetric.metric q y)
      (C2ChartOneForm.valueL w hw 2 (by norm_num) Q y)
      (C2ChartOneForm.valueL w hw 2 (by norm_num) (sourceValue w hi (c := b) (r := r) φ hφ hc hs v 2) y) ∂(w).sourceMeasure at h
  rw [value_roundtrip w hi hw φ hφ hc hs v 2 (by norm_num)] at h
  exact h

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem full_test_support (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) :
    ∀ᵐ x ∂domainMeasure (ball b r),x∉(w).toWindow.image →
      BoundedTestCovariantTensor.full (domainMeasure (ball b r)) (sourceDerivative w hi (c := b) (r := r) φ hφ hc hs v) A
        (sourceValue w hi (c := b) (r := r) φ hφ hc hs v (⊤ : ℝ≥0∞)) x=0 := by
  filter_upwards [LocalChartCompactTestCovariance.source_derivative_support w hi (c := b) (r := r) φ hφ hc hs v hs (Subset.rfl),
    LocalChartCompactTestCovariance.source_value_support w hi (c := b) (r := r) φ hφ hc hs v hs (Subset.rfl) (⊤ : ℝ≥0∞),
    BoundedTestCovariantTensor.full_ae (domainMeasure (ball b r)) (sourceDerivative w hi (c := b) (r := r) φ hφ hc hs v) A
      (sourceValue w hi (c := b) (r := r) φ hφ hc hs v (⊤ : ℝ≥0∞))] with x hD hP he
  intro hx
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro l
  rw [he j l,hD hx,hP hx]
  simp only [PiLp.zero_apply,sub_self,zero_add]
  change (Reuse.realCommutator (V := MatrixFiber rank) (A x j)) 0-
    (Reuse.realCommutator (V := MatrixFiber rank) (A x l)) 0=0
  simp only [map_zero,sub_self]

theorem two_pair (F : Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) :
    curvaturePair s F (sourceDerivative w hi (c := b) (r := r) φ hφ hc hs v) A
      (sourceValue w hi (c := b) (r := r) φ hφ hc hs v (⊤ : ℝ≥0∞))=
      ∫ y,twoTerm G c i d φ hφ hc v F A y ∂(w).sourceMeasure := by
  have h := NormalizedMetricLpPairingTransport.two_pair_transport s (NormalizedInteriorTransitionWindow.inner d) hw F
    (BoundedTestCovariantTensor.full (domainMeasure (ball b r)) (sourceDerivative w hi (c := b) (r := r) φ hφ hc hs v) A
      (sourceValue w hi (c := b) (r := r) φ hφ hc hs v (⊤ : ℝ≥0∞))) (full_test_support G c i d φ hφ hc hs v A)
  change curvaturePair s F (sourceDerivative w hi (c := b) (r := r) φ hφ hc hs v) A
      (sourceValue w hi (c := b) (r := r) φ hφ hc hs v (⊤ : ℝ≥0∞))=
    ∫ y,NormalizedMetricPointwisePairing.two (NormalizedChartMetric.metric q y)
      (fun j l => C2ChartOneForm.principalPull w hw F y j l)
      (fun j l => C2ChartOneForm.principalPull w hw (BoundedTestCovariantTensor.full (domainMeasure (ball b r))
        (sourceDerivative w hi (c := b) (r := r) φ hφ hc hs v) A
        (sourceValue w hi (c := b) (r := r) φ hφ hc hs v (⊤ : ℝ≥0∞))) y j l) ∂(w).sourceMeasure at h
  rw [←LocalChartCompactTestCovariance.covariant_roundtrip w hi hw φ hφ hc hs v A] at h
  exact h

include hs hBU in
theorem one_integrable (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) :
    Integrable (oneTerm G c i d φ hφ hc v Q) (w).sourceMeasure := by
  have h := NormalizedMetricLpPairingTransport.one_integrable s (NormalizedInteriorTransitionWindow.inner d) hw
    Q (sourceValue w hi (c := b) (r := r) φ hφ hc hs v 2)
  change Integrable (fun y => NormalizedMetricPointwisePairing.one (NormalizedChartMetric.metric q y)
    (C2ChartOneForm.valueL w hw 2 (by norm_num) Q y)
    (C2ChartOneForm.valueL w hw 2 (by norm_num) (sourceValue w hi (c := b) (r := r) φ hφ hc hs v 2) y)) (w).sourceMeasure at h
  rw [value_roundtrip w hi hw φ hφ hc hs v 2 (by norm_num)] at h
  exact h

include hs hBU in
theorem two_integrable (F : Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) :
    Integrable (twoTerm G c i d φ hφ hc v F A) (w).sourceMeasure := by
  have h := NormalizedMetricLpPairingTransport.two_integrable s (NormalizedInteriorTransitionWindow.inner d) hw F
    (BoundedTestCovariantTensor.full (domainMeasure (ball b r)) (sourceDerivative w hi (c := b) (r := r) φ hφ hc hs v) A
      (sourceValue w hi (c := b) (r := r) φ hφ hc hs v (⊤ : ℝ≥0∞)))
  change Integrable (fun y => NormalizedMetricPointwisePairing.two (NormalizedChartMetric.metric q y)
    (fun j l => C2ChartOneForm.principalPull w hw F y j l)
    (fun j l => C2ChartOneForm.principalPull w hw (BoundedTestCovariantTensor.full (domainMeasure (ball b r))
      (sourceDerivative w hi (c := b) (r := r) φ hφ hc hs v) A
      (sourceValue w hi (c := b) (r := r) φ hφ hc hs v (⊤ : ℝ≥0∞))) y j l)) (w).sourceMeasure at h
  rw [←LocalChartCompactTestCovariance.covariant_roundtrip w hi hw φ hφ hc hs v A] at h
  exact h

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M]
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (O : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)

def expression (t : ℝ) : ℝ :=
  (∫ y,oneTerm G c i d φ hφ hc v (GeometricTemporalBallFields.forcing G c i hBU u O t) y ∂(w).sourceMeasure)+
  ∫ y,twoTerm G c i d φ hφ hc v (GeometricTemporalBallFields.nodeAt G c i hBU u O t).connection.curvature
    (GeometricTemporalBallFields.nodeAt G c i hBU u O t).connection.two y ∂(w).sourceMeasure

theorem physical_expression_eq (t : ℝ) :
    GeometricNormalizedCompactTests.testExpression G c i hBU u O d φ hφ hc hs v t=
      expression G c i hBU d φ hφ hc v u O t :=
  congrArg₂ (fun a b : ℝ => a+b)
    (one_pair G c i hBU d φ hφ hc hs v (GeometricTemporalBallFields.forcing G c i hBU u O t))
    (two_pair G c i hBU d φ hφ hc hs v (GeometricTemporalBallFields.nodeAt G c i hBU u O t).connection.curvature
      (GeometricTemporalBallFields.nodeAt G c i hBU u O t).connection.two)

theorem ae_all_tests : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    ∀ (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
      tsupport φ⊆(w).U → ∀ (v : CoefficientFiber rank), (∀ a,v a∈G.lie) →
      expression G c i hBU d φ hφ hc v u O t=0 := by
  filter_upwards [GeometricNormalizedCompactTests.ae_all_tests G c i hBU u O d] with t ht
  intro φ hφ hc hs v hv
  rw [←physical_expression_eq G c i hBU d φ hφ hc hs v u O t]
  exact ht φ hφ hc hs v hv

end
end YangMillsUniqueness.Geometry.GeometricNormalizedMetricEquation
