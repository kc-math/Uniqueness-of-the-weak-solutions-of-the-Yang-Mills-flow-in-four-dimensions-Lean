import YangMillsUniqueness.Geometry.GeometricTemporalMetricEvolution
import YangMillsUniqueness.Geometry.MetricCriticalTestPairing
import YangMillsUniqueness.Spatial.CompactCriticalLieApproximation

/-! The same actual temporal gauge's curved metric equation admits all
compactly supported H1 Lie tests with their critical L4 representatives.
The common time set precedes the choice of the unbounded test. Smooth
compact Lie approximation and the critical tensor limit are constructed. -/

namespace YangMillsUniqueness.Geometry.GeometricTemporalMetricCriticalTests
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment WeakNormalBallTrace ManifoldTangentMetric CocycleWeakFlowSetting
open MetricPatchWeakPairing GeometricTemporalBallFields
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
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

def testExpression (hr : 0<r) (q : Values (rank := rank) b r) (D : Gradients (rank := rank) b r)
    (hw : ∀ j, WeakGradient (ball b r) (q j) (D j)) (t : ℝ) : ℝ :=
  onePair (GeometricBallSmoothEquation.patch G c i hBU) (forcing G c i hBU u O t) (WeakConnectionSobolev.valueTwo q)+
    MetricCriticalTestPairing.pair (GeometricBallSmoothEquation.patch G c i hBU)
      (nodeAt G c i hBU u O t).connection.curvature (HilbertArrayLp.assemble (domainMeasure (ball b r)) 2 D)
      (nodeAt G c i hBU u O t).connection.four (WeakConnectionSobolev.valueFour b hr q D hw)

theorem ae_all_critical_tests (hr : 0<r) {K : Set Domain} (hK : IsCompact K) (hKB : K⊆ball b r) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), ∀ (q : Values (rank := rank) b r) (D : Gradients (rank := rank) b r)
      (hw : ∀ j, WeakGradient (ball b r) (q j) (D j)),
      (∀ᵐ x ∂domainMeasure (ball b r), ∀ j, q j x∈G.lie) →
      (∀ j, ∀ᵐ x ∂domainMeasure (ball b r), x∉K → q j x=0) →
      testExpression G c i hBU u O hr q D hw t=0 := by
  let C := CompactInteriorCutoff.data hK isOpen_ball hKB
  filter_upwards [GeometricTemporalMetricSpatialEquation.ae_spatial_equation G c i hBU u O C.compact_support C.support_subset] with t ht
  intro q D hw hl hs
  obtain ⟨f,Q₂,Q₄,Dn,hf,hc,hSup,hLie,hQ₂,hQ₄,hDn,hQt,hFt,hDt⟩ :=
    CompactCriticalLieApproximation.exists_approximation G hr C q D hw hl hs
  have hzero (n : ℕ) :
      onePair (GeometricBallSmoothEquation.patch G c i hBU) (forcing G c i hBU u O t) (Q₂ n)+
      MetricCriticalTestPairing.pair (GeometricBallSmoothEquation.patch G c i hBU)
        (nodeAt G c i hBU u O t).connection.curvature (Dn n) (nodeAt G c i hBU u O t).connection.four (Q₄ n)=0 := by
    have hQ : Q₂ n=CompactSmoothOneFormLp.value (domainMeasure (ball b r)) (f n) (hf n) (hc n) 2 :=
      Lp.ext ((hQ₂ n).trans (CompactSmoothOneFormLp.value_ae (domainMeasure (ball b r)) (f n) (hf n) (hc n) 2).symm)
    have hD : Dn n=CompactSmoothOneFormLp.derivative (domainMeasure (ball b r)) (f n) (hf n) (hc n) :=
      Lp.ext ((hDn n).trans (CompactSmoothOneFormLp.derivative_ae (domainMeasure (ball b r)) (f n) (hf n) (hc n)).symm)
    have hp := MetricCriticalTestPairing.eq_bounded (GeometricBallSmoothEquation.patch G c i hBU)
      (nodeAt G c i hBU u O t).connection.curvature (Dn n) (nodeAt G c i hBU u O t).connection.four
      (nodeAt G c i hBU u O t).connection.two (Q₄ n)
      (CompactSmoothOneFormLp.value (domainMeasure (ball b r)) (f n) (hf n) (hc n) ∞)
      ((nodeAt G c i hBU u O t).connection.four_ae.trans (nodeAt G c i hBU u O t).connection.two_ae.symm)
      ((hQ₄ n).trans (CompactSmoothOneFormLp.value_ae (domainMeasure (ball b r)) (f n) (hf n) (hc n) ∞).symm)
    rw [hp,hQ,hD]
    exact ht (f n) (hf n) (hc n) (hSup n) (hLie n)
  have hlim := MetricCriticalTestPairing.tendsto_expression (GeometricBallSmoothEquation.patch G c i hBU)
    (forcing G c i hBU u O t) (nodeAt G c i hBU u O t).connection.curvature
    (nodeAt G c i hBU u O t).connection.four hQt hDt hFt
  have heq : (fun n => onePair (GeometricBallSmoothEquation.patch G c i hBU) (forcing G c i hBU u O t) (Q₂ n)+
      MetricCriticalTestPairing.pair (GeometricBallSmoothEquation.patch G c i hBU)
        (nodeAt G c i hBU u O t).connection.curvature (Dn n) (nodeAt G c i hBU u O t).connection.four (Q₄ n))=
      fun _ : ℕ => (0 : ℝ) := funext hzero
  rw [heq] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

theorem ae_all_evolution_tests (hr : 0<r) {K : Set Domain} (hK : IsCompact K) (hKB : K⊆ball b r) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), ∀ (q : Values (rank := rank) b r) (D : Gradients (rank := rank) b r)
      (hw : ∀ j, WeakGradient (ball b r) (q j) (D j)),
      (∀ᵐ x ∂domainMeasure (ball b r), ∀ j, q j x∈G.lie) →
      (∀ j, ∀ᵐ x ∂domainMeasure (ball b r), x∉K → q j x=0) →
      onePair (GeometricBallSmoothEquation.patch G c i hBU)
        (O.temporal.velocity t-ConstructedTemporalEvolutionFields.covariant O t) (WeakConnectionSobolev.valueTwo q)+
      MetricCriticalTestPairing.pair (GeometricBallSmoothEquation.patch G c i hBU)
        (nodeAt G c i hBU u O t).connection.curvature (HilbertArrayLp.assemble (domainMeasure (ball b r)) 2 D)
        (nodeAt G c i hBU u O t).connection.four (WeakConnectionSobolev.valueFour b hr q D hw)=0 := by
  have hv := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self) (GeometricTemporalMetricEvolution.velocity_eq G c i hBU u O)
  filter_upwards [ae_all_critical_tests G c i hBU u O hr hK hKB,hv] with t ht hv
  intro q D hw hl hs
  have he : O.temporal.velocity t-ConstructedTemporalEvolutionFields.covariant O t=forcing G c i hBU u O t := sub_eq_iff_eq_add.mpr hv
  rw [he]
  exact ht q D hw hl hs

end
end YangMillsUniqueness.Geometry.GeometricTemporalMetricCriticalTests
