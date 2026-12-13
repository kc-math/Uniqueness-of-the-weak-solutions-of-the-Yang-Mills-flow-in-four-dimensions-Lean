import YangMillsUniqueness.Geometry.GeometricTemporalMetricCriticalTests
import YangMillsUniqueness.Gauge.NodeCutoffDifferenceTest
import YangMillsUniqueness.Geometry.GeometricPairedBallSmallness
import YangMillsUniqueness.Analysis.ConstructedTemporalInitialCompatibility

/-! The actual cutoff difference of two constructed temporal gauge
outputs is admitted to both curved metric equations on common valid
times. Their genuine velocity difference satisfies the resulting exact
comparison identity. The common actual initial gauge gives zero initial
difference; no energy inequality or uniqueness conclusion is assumed. -/

namespace YangMillsUniqueness.Geometry.GeometricCriticalComparisonTests
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open MetricPatchWeakPairing GeometricTemporalBallFields
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (U : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
  (V : GeometricBallTemporalCoulomb.Output G c i hBU v hT P₀)

def difference (t : ℝ) : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)) :=
  (nodeAt G c i hBU u U t).connection.two-(nodeAt G c i hBU v V t).connection.two

def testTwo (χ : Domain → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (t : ℝ) :=
  NodeCutoffDifferenceTest.two χ hχ (nodeAt G c i hBU u U t) (nodeAt G c i hBU v V t)

def testFour (hr : 0<r) (χ : Domain → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (t : ℝ) :=
  NodeCutoffDifferenceTest.four χ hχ (nodeAt G c i hBU u U t) (nodeAt G c i hBU v V t) hr

def testTensor (χ : Domain → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (t : ℝ) :=
  NodeCutoffDifferenceTest.tensor χ hχ (nodeAt G c i hBU u U t) (nodeAt G c i hBU v V t)

theorem difference_initial : difference G c i hBU u v U V 0=0 := by
  have h0 := GeometricPairedBallSmallness.initial_connection_eq G c i u v hT.le hBU
  have he := ConstructedTemporalInitialCompatibility.two_eq U V h0
  change (U.node (projIcc 0 T hT.le 0)).connection.two-(V.node (projIcc 0 T hT.le 0)).connection.two=0
  rw [projIcc_of_mem hT.le (show (0 : ℝ)∈Icc 0 T from ⟨le_rfl,hT.le⟩)]
  exact sub_eq_zero.mpr he

theorem difference_continuous : Continuous (difference G c i hBU u v U V) :=
  (RelativeGaugePath.two_continuous U.intervalPath).sub (RelativeGaugePath.two_continuous V.intervalPath)

theorem testTwo_eq (χ : Domain → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (t : ℝ) :
    testTwo G c i hBU u v U V χ hχ t=
      SmoothBallMultiplier.multiply b r χ hχ.continuous (difference G c i hBU u v U V t) :=
  NodeCutoffDifferenceTest.two_eq χ hχ _ _

theorem testFour_eq (hr : 0<r) (χ : Domain → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (t : ℝ) :
    testFour G c i hBU u v U V hr χ hχ t=
      SmoothBallCriticalMultiplier.multiplyFour b r χ hχ.continuous
        ((nodeAt G c i hBU u U t).connection.four-(nodeAt G c i hBU v V t).connection.four) :=
  NodeCutoffDifferenceTest.four_eq χ hχ _ _ hr

theorem testTwo_continuous (χ : Domain → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) :
    Continuous (testTwo G c i hBU u v U V χ hχ) := by
  have he : testTwo G c i hBU u v U V χ hχ=
      fun t => SmoothBallMultiplier.multiply b r χ hχ.continuous (difference G c i hBU u v U V t) :=
    funext (testTwo_eq G c i hBU u v U V χ hχ)
  rw [he]
  exact (SmoothBallMultiplier.multiply b r χ hχ.continuous).continuous.comp (difference_continuous G c i hBU u v U V)

theorem testFour_continuous (hr : 0<r) (χ : Domain → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) :
    Continuous (testFour G c i hBU u v U V hr χ hχ) := by
  have he : testFour G c i hBU u v U V hr χ hχ=
      fun t => SmoothBallCriticalMultiplier.multiplyFour b r χ hχ.continuous
        ((nodeAt G c i hBU u U t).connection.four-(nodeAt G c i hBU v V t).connection.four) :=
    funext (testFour_eq G c i hBU u v U V hr χ hχ)
  rw [he]
  exact (SmoothBallCriticalMultiplier.multiplyFour b r χ hχ.continuous).continuous.comp
    ((U.four_continuous.comp continuous_projIcc).sub (V.four_continuous.comp continuous_projIcc))

theorem ae_comparison_equation (hr : 0<r) (χ : Domain → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ⊆ball b r) : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    onePair (GeometricBallSmoothEquation.patch G c i hBU) (U.temporal.velocity t-V.temporal.velocity t)
      (testTwo G c i hBU u v U V χ hχ t)+
    MetricCriticalTestPairing.pair (GeometricBallSmoothEquation.patch G c i hBU)
      (nodeAt G c i hBU u U t).connection.curvature (testTensor G c i hBU u v U V χ hχ t)
      (nodeAt G c i hBU u U t).connection.four (testFour G c i hBU u v U V hr χ hχ t)-
    MetricCriticalTestPairing.pair (GeometricBallSmoothEquation.patch G c i hBU)
      (nodeAt G c i hBU v V t).connection.curvature (testTensor G c i hBU u v U V χ hχ t)
      (nodeAt G c i hBU v V t).connection.four (testFour G c i hBU u v U V hr χ hχ t)=
    onePair (GeometricBallSmoothEquation.patch G c i hBU)
      (ConstructedTemporalEvolutionFields.covariant U t-ConstructedTemporalEvolutionFields.covariant V t)
      (testTwo G c i hBU u v U V χ hχ t) := by
  filter_upwards [GeometricTemporalMetricCriticalTests.ae_all_evolution_tests G c i hBU u U hr hc hs,
    GeometricTemporalMetricCriticalTests.ae_all_evolution_tests G c i hBU v V hr hc hs] with t hU hV
  let P := nodeAt G c i hBU u U t
  let Q := nodeAt G c i hBU v V t
  have hu := hU (NodeCutoffDifferenceTest.values χ hχ P Q) (NodeCutoffDifferenceTest.gradients χ hχ P Q)
    (NodeCutoffDifferenceTest.weak_gradients χ hχ P Q hr) (NodeCutoffDifferenceTest.mem_lie χ hχ P Q)
    (NodeCutoffDifferenceTest.support χ hχ P Q)
  have hv := hV (NodeCutoffDifferenceTest.values χ hχ P Q) (NodeCutoffDifferenceTest.gradients χ hχ P Q)
    (NodeCutoffDifferenceTest.weak_gradients χ hχ P Q hr) (NodeCutoffDifferenceTest.mem_lie χ hχ P Q)
    (NodeCutoffDifferenceTest.support χ hχ P Q)
  change onePair (GeometricBallSmoothEquation.patch G c i hBU)
    (U.temporal.velocity t-ConstructedTemporalEvolutionFields.covariant U t) (testTwo G c i hBU u v U V χ hχ t)+
    MetricCriticalTestPairing.pair (GeometricBallSmoothEquation.patch G c i hBU) P.connection.curvature
      (testTensor G c i hBU u v U V χ hχ t) P.connection.four (testFour G c i hBU u v U V hr χ hχ t)=0 at hu
  change onePair (GeometricBallSmoothEquation.patch G c i hBU)
    (V.temporal.velocity t-ConstructedTemporalEvolutionFields.covariant V t) (testTwo G c i hBU u v U V χ hχ t)+
    MetricCriticalTestPairing.pair (GeometricBallSmoothEquation.patch G c i hBU) Q.connection.curvature
      (testTensor G c i hBU u v U V χ hχ t) Q.connection.four (testFour G c i hBU u v U V hr χ hχ t)=0 at hv
  simp only [onePair,inner_sub_left] at hu hv ⊢
  linarith

end
end YangMillsUniqueness.Geometry.GeometricCriticalComparisonTests
