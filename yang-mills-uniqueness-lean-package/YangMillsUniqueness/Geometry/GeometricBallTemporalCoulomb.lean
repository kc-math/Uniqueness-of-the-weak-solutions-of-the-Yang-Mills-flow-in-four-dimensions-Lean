import YangMillsUniqueness.Geometry.GeometricPhysicalBallSource
import YangMillsUniqueness.Analysis.WeakSourceCoulombTemporalConstruction

/-! Actual geometric ball sources produce normalized temporal Coulomb
outputs. The initial H1 graph, weak curvature, positive-time proper
smooth orbit, interval velocity and weak derivative are derived from
the geometric solution. These use Euclidean coordinate Coulomb
normalization; no metric-divergence identity is inferred from it. -/

namespace YangMillsUniqueness.Geometry.GeometricBallTemporalCoulomb
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment WeakNormalBallTrace HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hr : 0<r)
  (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)

omit hr in
abbrev Output (hT : 0<T) (P₀ : DiscreteRelativeGenerator.Node G b r) :=
  ConstructedCoulombTemporal.Output G b r T (UniformSmoothCoulombBall.rho rank) hT
    (GeometricPhysicalBallPath.connectionPath G c i hBU u) (GeometricPhysicalBallPath.curvaturePath G c i hBU u)
    P₀.gauge.val (RestrictedWeakTimePrimitive.velocity (GeometricPhysicalBallPath.velocity_memLp G c i hBU u))

variable
  (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (hw : WeakGradient (CompactBundleCover.patches i).U S D)
  (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, S x∈G.carrier)
  {W : Set Domain} (hW : IsOpen W) (hKW : (CompactBundleCover.patches i).K⊆W)
  (B : ℝ → MatrixConnection rank)
  (hB : ∀ t∈Ioc 0 T, ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => B t x j) W)
  (hLie : ∀ t∈Ioc 0 T, ∀ x∈W, ∀ j, B t x j∈G.lie)
  (hImage : ∀ t∈Ioc 0 T, MetricRoughGaugeLocalEquation.localConnection G c i S D hG
    ((setting G c).coefficient (u.connection t)) =ᵐ[domainMeasure (CompactBundleCover.patches i).U]
      SmoothConnectionGauge.valueField (B t))
  (hsmall : ∀ t : Icc (0 : ℝ) T,
    ‖GeometricPhysicalBallPath.curvaturePath G c i hBU u t‖<UniformSmoothCoulombBall.epsilon rank)

include hr hw hG hW hKW hB hLie hImage hsmall in
theorem exists_initial_output (hT : 0<T) :
    ∃ P₀ : DiscreteRelativeGenerator.Node G b r,
      P₀.physical=GeometricPhysicalBallPath.connectionPath G c i hBU u ⟨0,le_rfl,hT.le⟩ ∧
      P₀.connection.curvature=TensorCurvatureTransfer.conjugate P₀.gauge.val
        (GeometricPhysicalBallPath.curvaturePath G c i hBU u ⟨0,le_rfl,hT.le⟩) P₀.orthogonal.property ∧
      ‖P₀.connection.four‖≤UniformSmoothCoulombBall.rho rank ∧ Nonempty (Output G c i hBU u hT P₀) :=
  WeakSourceCoulombTemporalConstruction.exists_initial_output G b hr hT
    (GeometricPhysicalBallPath.connectionPath G c i hBU u) (GeometricPhysicalBallPath.curvaturePath G c i hBU u)
    (GeometricPhysicalBallInitial.values G c i hBU z) (GeometricPhysicalBallInitial.gradients G c i hBU z)
    (GeometricPhysicalBallInitial.weak_gradients G c i hBU z) (GeometricPhysicalBallPath.initial_value G c i hBU u hT.le)
    (GeometricPhysicalBallPath.connection_lie G c i hBU u) (GeometricPhysicalBallPath.weak_curvature G c i hBU u)
    (GeometricPhysicalBallSmoothOrbit.positive_representative G c i hBU u S D hw hG hW hKW B hB hLie hImage) hsmall
    (GeometricPhysicalBallPath.velocity G c i hBU u) (GeometricPhysicalBallPath.velocity_memLp G c i hBU u)
    (GeometricPhysicalBallPath.clamped_weakTimeDerivative G c i hBU u hT.le)

include hr hw hG hW hKW hB hLie hImage hsmall in
theorem nonempty_with_initial (hT : 0<T) (P₀ : DiscreteRelativeGenerator.Node G b r)
    (hP : P₀.physical=GeometricPhysicalBallPath.connectionPath G c i hBU u ⟨0,le_rfl,hT.le⟩)
    (hF : P₀.connection.curvature=TensorCurvatureTransfer.conjugate P₀.gauge.val
      (GeometricPhysicalBallPath.curvaturePath G c i hBU u ⟨0,le_rfl,hT.le⟩) P₀.orthogonal.property)
    (hs : ‖P₀.connection.four‖≤UniformSmoothCoulombBall.rho rank) :
    Nonempty (Output G c i hBU u hT P₀) :=
  WeakSourceCoulombTemporalConstruction.nonempty_output_with_initial G b hr hT
    (GeometricPhysicalBallPath.connectionPath G c i hBU u) (GeometricPhysicalBallPath.curvaturePath G c i hBU u)
    (GeometricPhysicalBallInitial.values G c i hBU z) (GeometricPhysicalBallInitial.gradients G c i hBU z)
    (GeometricPhysicalBallInitial.weak_gradients G c i hBU z) (GeometricPhysicalBallPath.initial_value G c i hBU u hT.le)
    (GeometricPhysicalBallPath.connection_lie G c i hBU u) (GeometricPhysicalBallPath.weak_curvature G c i hBU u)
    (GeometricPhysicalBallSmoothOrbit.positive_representative G c i hBU u S D hw hG hW hKW B hB hLie hImage) hsmall
    P₀ hP hF hs (GeometricPhysicalBallPath.velocity G c i hBU u) (GeometricPhysicalBallPath.velocity_memLp G c i hBU u)
    (GeometricPhysicalBallPath.clamped_weakTimeDerivative G c i hBU u hT.le)

end
end YangMillsUniqueness.Geometry.GeometricBallTemporalCoulomb
