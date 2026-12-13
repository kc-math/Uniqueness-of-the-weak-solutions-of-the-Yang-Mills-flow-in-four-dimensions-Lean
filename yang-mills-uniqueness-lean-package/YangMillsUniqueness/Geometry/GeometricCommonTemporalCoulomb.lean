import YangMillsUniqueness.Geometry.GeometricPairedBallSmallness
import YangMillsUniqueness.Geometry.GeometricBallTemporalCoulomb
import YangMillsUniqueness.Analysis.ConstructedTemporalInitialCompatibility

/-! Two actual geometric solutions with the same H1 initial connection
admit normalized temporal coordinate-Coulomb gauges on one constructed
physical ball, using the same initial proper gauge. The actual initial
target values, full derivative tensors and critical classes agree.
Structural positive-time fixed smooth orbits remain explicit. -/

namespace YangMillsUniqueness.Geometry.GeometricCommonTemporalCoulomb
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment WeakNormalBallTrace HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

theorem exists_common_outputs {T : ℝ} {z : Initial G c}
    (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T) (i : Index G c)
    {b : Domain} (hb : b∈(CompactBundleCover.patches i).U)
    (Su : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (Du : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (hwu : WeakGradient (CompactBundleCover.patches i).U Su Du)
    (hGu : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, Su x∈G.carrier)
    {Wu : Set Domain} (hWu : IsOpen Wu) (hKWu : (CompactBundleCover.patches i).K⊆Wu)
    (Bu : ℝ → MatrixConnection rank)
    (hBu : ∀ t∈Ioc 0 T, ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Bu t x j) Wu)
    (hLiu : ∀ t∈Ioc 0 T, ∀ x∈Wu, ∀ j, Bu t x j∈G.lie)
    (hIu : ∀ t∈Ioc 0 T, MetricRoughGaugeLocalEquation.localConnection G c i Su Du hGu
      ((setting G c).coefficient (u.connection t)) =ᵐ[domainMeasure (CompactBundleCover.patches i).U]
        SmoothConnectionGauge.valueField (Bu t))
    (Sv : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (Dv : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (hwv : WeakGradient (CompactBundleCover.patches i).U Sv Dv)
    (hGv : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, Sv x∈G.carrier)
    {Wv : Set Domain} (hWv : IsOpen Wv) (hKWv : (CompactBundleCover.patches i).K⊆Wv)
    (Bv : ℝ → MatrixConnection rank)
    (hBv : ∀ t∈Ioc 0 T, ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Bv t x j) Wv)
    (hLiv : ∀ t∈Ioc 0 T, ∀ x∈Wv, ∀ j, Bv t x j∈G.lie)
    (hIv : ∀ t∈Ioc 0 T, MetricRoughGaugeLocalEquation.localConnection G c i Sv Dv hGv
      ((setting G c).coefficient (v.connection t)) =ᵐ[domainMeasure (CompactBundleCover.patches i).U]
        SmoothConnectionGauge.valueField (Bv t))
    {R : ℝ} (hR : 0<R) :
    ∃ (r : ℝ) (_hr : 0<r) (hBU : ball b r⊆(CompactBundleCover.patches i).U), r<R ∧
      (∀ t : Icc (0 : ℝ) T,
        ‖GeometricPhysicalBallPath.curvaturePath G c i hBU u t‖<UniformSmoothCoulombBall.epsilon rank ∧
        ‖GeometricPhysicalBallPath.curvaturePath G c i hBU v t‖<UniformSmoothCoulombBall.epsilon rank) ∧
      ∃ P₀ : DiscreteRelativeGenerator.Node G b r,
        P₀.physical=GeometricPhysicalBallPath.connectionPath G c i hBU u ⟨0,le_rfl,hT.le⟩ ∧
        P₀.connection.curvature=TensorCurvatureTransfer.conjugate P₀.gauge.val
          (GeometricPhysicalBallPath.curvaturePath G c i hBU u ⟨0,le_rfl,hT.le⟩) P₀.orthogonal.property ∧
        ‖P₀.connection.four‖≤UniformSmoothCoulombBall.rho rank ∧
      ∃ (U : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
        (Z : GeometricBallTemporalCoulomb.Output G c i hBU v hT P₀),
        (U.node ⟨0,le_rfl,hT.le⟩).gauge.val=(Z.node ⟨0,le_rfl,hT.le⟩).gauge.val ∧
        (U.node ⟨0,le_rfl,hT.le⟩).connection.two=(Z.node ⟨0,le_rfl,hT.le⟩).connection.two ∧
        (U.node ⟨0,le_rfl,hT.le⟩).connection.four=(Z.node ⟨0,le_rfl,hT.le⟩).connection.four ∧
        (U.node ⟨0,le_rfl,hT.le⟩).connection.tensor=(Z.node ⟨0,le_rfl,hT.le⟩).connection.tensor := by
  obtain ⟨r,hr,hBU,hrR,hsmallu,hsmallv⟩ := GeometricPairedBallSmallness.exists_radius G c i u v hb
    (UniformSmoothCoulombBall.epsilon_pos rank) (UniformSmoothCoulombBall.epsilon_pos rank) hR
  obtain ⟨P₀,hP,hF,hPs,⟨U⟩⟩ := GeometricBallTemporalCoulomb.exists_initial_output
    G c i hr hBU u Su Du hwu hGu hWu hKWu Bu hBu hLiu hIu hsmallu hT
  have hA0 := GeometricPairedBallSmallness.initial_connection_eq G c i u v hT.le hBU
  have hF0 := GeometricPairedBallSmallness.initial_curvature_eq G c i u v hT.le hBU
  have hPv : P₀.physical=GeometricPhysicalBallPath.connectionPath G c i hBU v ⟨0,le_rfl,hT.le⟩ := hP.trans hA0
  have hFv : P₀.connection.curvature=TensorCurvatureTransfer.conjugate P₀.gauge.val
      (GeometricPhysicalBallPath.curvaturePath G c i hBU v ⟨0,le_rfl,hT.le⟩) P₀.orthogonal.property := by
    rw [←hF0]
    exact hF
  obtain ⟨Z⟩ := GeometricBallTemporalCoulomb.nonempty_with_initial
    G c i hr hBU v Sv Dv hwv hGv hWv hKWv Bv hBv hLiv hIv hsmallv hT P₀ hPv hFv hPs
  refine ⟨r,hr,hBU,hrR,fun t => ⟨hsmallu t,hsmallv t⟩,P₀,hP,hF,hPs,U,Z,
    ConstructedTemporalInitialCompatibility.gauge_eq U Z,
    ConstructedTemporalInitialCompatibility.two_eq U Z hA0,
    ConstructedTemporalInitialCompatibility.four_eq U Z hA0,
    ConstructedTemporalInitialCompatibility.tensor_eq U Z hA0⟩

end
end YangMillsUniqueness.Geometry.GeometricCommonTemporalCoulomb
