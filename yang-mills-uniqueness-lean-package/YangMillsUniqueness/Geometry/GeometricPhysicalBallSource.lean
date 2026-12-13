import YangMillsUniqueness.Geometry.GeometricPhysicalBallSmoothOrbit
import YangMillsUniqueness.Spatial.InteriorBallUniformSmallness

/-! Construct physical-ball source data at every interior chart point.
The radius, uniform curvature smallness, initial H1 arrays, actual weak
curvature, fixed positive-time smooth representative and local temporal
data all come from the geometric solution and its structural smooth orbit.
No small Coulomb nodes or separate ballwise analytic data are supplied. -/

namespace YangMillsUniqueness.Geometry.GeometricPhysicalBallSource
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment WeakNormalBallTrace WeakExterior ManifoldTangentMetric CocycleWeakFlowSetting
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

theorem exists_source {T : ℝ} {z : Initial G c}
    (u : Model.StruweTemporalSolution (setting G c) z T) (hT : 0 < T) (i : Index G c)
    {b : Domain} (hb : b ∈ (CompactBundleCover.patches i).U)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (hw : WeakGradient (CompactBundleCover.patches i).U S D)
    (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U, S x ∈ G.carrier)
    {V : Set Domain} (hV : IsOpen V) (hKV : (CompactBundleCover.patches i).K ⊆ V)
    (B : ℝ → MatrixConnection rank)
    (hB : ∀ t ∈ Ioc 0 T, ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => B t x j) V)
    (hLie : ∀ t ∈ Ioc 0 T, ∀ x ∈ V, ∀ j, B t x j ∈ G.lie)
    (hImage : ∀ t ∈ Ioc 0 T, MetricRoughGaugeLocalEquation.localConnection G c i S D hG
      ((setting G c).coefficient (u.connection t)) =ᵐ[domainMeasure (CompactBundleCover.patches i).U]
        SmoothConnectionGauge.valueField (B t))
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    ∃ (r : ℝ) (hr : 0 < r) (hBU : ball b r ⊆ (CompactBundleCover.patches i).U), r < R ∧
      (∀ t : Icc (0 : ℝ) T, ‖GeometricPhysicalBallPath.curvaturePath G c i hBU u t‖ < ε) ∧
      GeometricPhysicalBallPath.connectionPath G c i hBU u ⟨0,le_rfl,hT.le⟩=
        WeakConnectionSobolev.valueTwo (GeometricPhysicalBallInitial.values G c i hBU z) ∧
      (∀ j, WeakGradient (ball b r) (GeometricPhysicalBallInitial.values G c i hBU z j)
        (GeometricPhysicalBallInitial.gradients G c i hBU z j)) ∧
      GeometricPhysicalBallPath.curvaturePath G c i hBU u ⟨0,le_rfl,hT.le⟩=
        WeakConnectionSobolev.curvature b hr (GeometricPhysicalBallInitial.values G c i hBU z)
          (GeometricPhysicalBallInitial.gradients G c i hBU z) (GeometricPhysicalBallInitial.weak_gradients G c i hBU z) ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂domainMeasure (ball b r), ∀ j,
        GeometricPhysicalBallPath.connectionPath G c i hBU u t x j ∈ G.lie) ∧
      (∀ t : Icc (0 : ℝ) T, WeakCurvature (ball b r)
        (GeometricPhysicalBallPath.connectionPath G c i hBU u t) (GeometricPhysicalBallPath.curvaturePath G c i hBU u t)) ∧
      (∀ t : Icc (0 : ℝ) T, 0 < (t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
        (GeometricPhysicalBallPath.connectionPath G c i hBU u t)) ∧
      MemLp (GeometricPhysicalBallPath.velocity G c i hBU u) 2 (volume.restrict (Icc 0 T)) ∧
      Model.HasWeakTimeDerivative (ContinuousTimeLpTest.clamped hT.le (GeometricPhysicalBallPath.connectionPath G c i hBU u))
        (GeometricPhysicalBallPath.velocity G c i hBU u) T := by
  have hFc : ContinuousOn (fun t => CocycleIntrinsicTwoFormL2Space.localValue G c i
      ((setting G c).curvature (u.connection t))) (Icc 0 T) :=
    (CocycleIntrinsicTwoFormL2Space.localValue G c i).continuous.comp_continuousOn u.curvature_continuous
  obtain ⟨a,ha,hBU,haR,hsmall⟩ := InteriorBallUniformSmallness.exists_ball (CompactBundleCover.patches i).open_patch hb
    (fun t => CocycleIntrinsicTwoFormL2Space.localValue G c i ((setting G c).curvature (u.connection t))) hFc
    hε (show 0 < R/2 from div_pos hR (by norm_num))
  have hr : 0 < 2*a := mul_pos (by norm_num) ha
  refine ⟨2*a,hr,hBU,(by linarith),?_,GeometricPhysicalBallPath.initial_value G c i hBU u hT.le,
    GeometricPhysicalBallInitial.weak_gradients G c i hBU z,?_,
    GeometricPhysicalBallPath.connection_lie G c i hBU u,GeometricPhysicalBallPath.weak_curvature G c i hBU u,
    GeometricPhysicalBallSmoothOrbit.positive_representative G c i hBU u S D hw hG hV hKV B hB hLie hImage,
    GeometricPhysicalBallPath.velocity_memLp G c i hBU u,
    GeometricPhysicalBallPath.clamped_weakTimeDerivative G c i hBU u hT.le⟩
  · intro t
    exact hsmall t t.property
  · change GeometricPhysicalBallData.curvature G c i hBU ((setting G c).curvature (u.connection 0))=_
    rw [u.initial_value]
    exact (GeometricPhysicalBallInitial.curvature_initial G c i hBU hr z).symm

end
end YangMillsUniqueness.Geometry.GeometricPhysicalBallSource
