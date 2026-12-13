import YangMillsUniqueness.Geometry.GeometricTemporalBallFields
import YangMillsUniqueness.Geometry.GeometricBallCommonTimes
import YangMillsUniqueness.Geometry.MetricGaugeVelocityPullback
import YangMillsUniqueness.Gauge.NodeInverseRecovery
import YangMillsUniqueness.Spatial.CompactSmoothOneFormLp

/-! The same actual temporal coordinate-Coulomb output satisfies the
curved metric spatial velocity equation. Common good times, actual
inverse weak tests and exact metric pairing covariance supply the
proof. All source, gauge and curvature identifications are derived. -/

namespace YangMillsUniqueness.Geometry.GeometricTemporalMetricSpatialEquation
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open MetricPatchWeakPairing MetricPatchCovariantPairing GeometricTemporalBallFields
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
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

def testExpression (f : Domain → CoefficientFiber rank)
    (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun x => f x j)) (hc : HasCompactSupport f) (t : ℝ) : ℝ :=
  onePair (GeometricBallSmoothEquation.patch G c i hBU) (forcing G c i hBU u O t)
      (CompactSmoothOneFormLp.value (domainMeasure (ball b r)) f hf hc 2)+
    curvaturePair (GeometricBallSmoothEquation.patch G c i hBU) (nodeAt G c i hBU u O t).connection.curvature
      (CompactSmoothOneFormLp.derivative (domainMeasure (ball b r)) f hf hc)
      (nodeAt G c i hBU u O t).connection.two
      (CompactSmoothOneFormLp.value (domainMeasure (ball b r)) f hf hc ∞)

theorem ae_spatial_equation {K : Set Domain} (hK : IsCompact K) (hKB : K⊆ball b r) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), ∀ (f : Domain → CoefficientFiber rank)
      (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun x => f x j)) (hc : HasCompactSupport f),
      tsupport f⊆K → (∀ x j, f x j∈G.lie) → testExpression G c i hBU u O f hf hc t=0 := by
  filter_upwards [GeometricBallCommonTimes.ae_all_bounded_tests G c i hBU u hT.le hK hKB,
    ae_restrict_mem measurableSet_Ioo] with t ht hI
  intro f hf hc hs hl
  let N := nodeAt G c i hBU u O t
  let R := FixedOrthogonalConjugationInverse.inverseValue N.gauge.val
  let DR := OpenInverseGauge.gradient N.derivative
  have hR : ∀ᵐ x ∂domainMeasure (ball b r), R x*MatrixFiber.transpose (R x)=1 :=
    FixedOrthogonalConjugationInverse.inverse_orthogonal N.gauge.val N.orthogonal.property
  have hwR : WeakGradient (ball b r) R DR := OpenInverseGauge.weakGradient N.gauge.val N.derivative N.weak_gradient
  have hGR : ∀ᵐ x ∂domainMeasure (ball b r), R x∈G.carrier :=
    OpenInverseGauge.inverse_mem_group G N.gauge.val N.gauge.property
  obtain ⟨C,q,E,χ,hC,hwq,hb,hLie,hSupp,_hq,hE,hχ,_hBound,hRaw⟩ :=
    OpenGaugeOneFormTests.exists_data G isOpen_ball R DR hwR hGR f hf hc hl
  have hSK (j : Fin 4) : ∀ᵐ x ∂domainMeasure (ball b r), x∉K → q j x=0 := by
    filter_upwards [hSupp j] with x hx
    exact fun hxK => hx (fun hxF => hxK (hs hxF))
  have hPoint := ht q E hwq C hC hb hLie hSK χ hχ
  have hm := MetricGaugeVelocityPullback.expression_eq (GeometricBallSmoothEquation.patch G c i hBU) R DR hR
    f (CompactSmoothOneFormLp.value (domainMeasure (ball b r)) f hf hc 2)
    (CompactSmoothOneFormLp.derivative (domainMeasure (ball b r)) f hf hc)
    (CompactSmoothOneFormLp.value (domainMeasure (ball b r)) f hf hc ∞) q E χ
    (CompactSmoothOneFormLp.value_ae (domainMeasure (ball b r)) f hf hc 2)
    (CompactSmoothOneFormLp.value_ae (domainMeasure (ball b r)) f hf hc ∞)
    (CompactSmoothOneFormLp.derivative_ae (domainMeasure (ball b r)) f hf hc)
    hχ hRaw hE (forcing G c i hBU u O t) N.connection.two N.connection.curvature
  have hV : FixedOrthogonalConjugation.coefficient R hR (forcing G c i hBU u O t)=
      GeometricPhysicalBallPath.velocity G c i hBU u t := inverse_forcing G c i hBU u O t
  have hF : TensorCurvatureTransfer.conjugate R N.connection.curvature hR=
      GeometricPhysicalBallData.curvature G c i hBU ((setting G c).curvature (u.connection t)) :=
    inverse_curvature G c i hBU u O ⟨hI.1.le,hI.2.le⟩
  have hA : OpenGaugeTestCovariance.transformedConnection R DR hR N.connection.two=
      GeometricPhysicalBallData.connection G c i hBU ((setting G c).coefficient (u.connection t)) :=
    (NodeInverseRecovery.inverse_gauged_connection N).trans (physical_at G c i hBU u O ⟨hI.1.le,hI.2.le⟩)
  rw [hV,hF,hA] at hm
  exact hm.symm.trans hPoint

end
end YangMillsUniqueness.Geometry.GeometricTemporalMetricSpatialEquation
