import YangMillsUniqueness.Geometry.NormalizedOneFormMetricOperator
import YangMillsUniqueness.Geometry.GeometricNormalizedMetricEquation
import YangMillsUniqueness.Geometry.GeometricTemporalMetricForcing

/-! The SAME geometric forcing has an actual normalized weighted L2
time class. Its bound follows by bounded linear transport of the existing
physical forcing class. The normalized metric weak equation is written
with this actual forcing in its scalar test slot. -/

namespace YangMillsUniqueness.Geometry.GeometricNormalizedForcing
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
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
local notation "d₀" => NormalizedInteriorTransitionWindow.inner d
local notation "w" => NormalizedChartTransitionWindow.window d₀

def value (t : ℝ) : Lp (CoefficientFiber rank) 2 (w).sourceMeasure :=
  NormalizedOneFormMetricOperator.weightedPull d₀ (GeometricTemporalBallFields.forcing G c i hBU u O t)

theorem value_mem_lie (t : ℝ) : ∀ᵐ y ∂(w).sourceMeasure,∀ j,value G c i hBU u O d t y j∈G.lie :=
  NormalizedOneFormMetricOperator.weightedPull_mem d₀ G.lie _
    (GeometricTemporalMetricForcing.forcing_mem_lie G c i hBU u O t)

theorem value_memLp : MemLp (value G c i hBU u O d) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
  ((GeometricTemporalMetricEvolution.forcing_memLp G c i hBU u O).mono_measure
    (Measure.restrict_mono_set volume Ioo_subset_Icc_self)).continuousLinearMap_comp
      (NormalizedOneFormMetricOperator.weightedPull d₀)

def timeClass : Lp (Lp (CoefficientFiber rank) 2 (w).sourceMeasure) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
  (NormalizedOneFormMetricOperator.weightedPull d₀).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T))
    (GeometricTemporalMetricForcing.forcingClass G c i hBU u O)

theorem timeClass_ae : timeClass G c i hBU u O d =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] value G c i hBU u O d := by
  filter_upwards [(NormalizedOneFormMetricOperator.weightedPull d₀).coeFn_compLpL
      (GeometricTemporalMetricForcing.forcingClass G c i hBU u O),
    GeometricTemporalMetricForcing.forcingClass_ae G c i hBU u O] with t he hf
  change timeClass G c i hBU u O d t=_ at he
  rw [he,hf]
  rfl

theorem norm_timeClass_le : ‖timeClass G c i hBU u O d‖≤
    ‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) d₀‖*
      ‖GeometricTemporalMetricForcing.physicalVelocityClass G c i hBU u‖ := by
  calc
    _ ≤ ‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) d₀‖*
        ‖GeometricTemporalMetricForcing.forcingClass G c i hBU u O‖ :=
      (NormalizedOneFormMetricOperator.weightedPull d₀).norm_compLp_le _
    _ = _ := by rw [GeometricTemporalMetricForcing.norm_forcingClass G c i hBU u O]

theorem norm_value_le (t : ℝ) : ‖value G c i hBU u O d t‖≤
    ‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) d₀‖*
      ‖GeometricPhysicalBallPath.velocity G c i hBU u t‖ := by
  have h := (NormalizedOneFormMetricOperator.weightedPull (rank := rank) d₀).le_opNorm
    (GeometricTemporalBallFields.forcing G c i hBU u O t)
  rwa [GeometricTemporalBallFields.norm_forcing G c i hBU u O t] at h

theorem one_integral (t : ℝ) (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (v : CoefficientFiber rank) :
    (∫ y,GeometricNormalizedMetricEquation.oneTerm G c i d φ hφ hc v
      (GeometricTemporalBallFields.forcing G c i hBU u O t) y ∂(w).sourceMeasure)=
      ∫ y,φ y*inner ℝ (value G c i hBU u O d t y) v ∂(w).sourceMeasure :=
  (NormalizedOneFormMetricOperator.integral_pair_eq_inner d₀ _ _).trans
    (NormalizedOneFormMetricOperator.scalar_pair d₀ _ φ hφ hc v)

theorem scalar_integrable (t : ℝ) (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (v : CoefficientFiber rank) :
    Integrable (fun y => φ y*inner ℝ (value G c i hBU u O d t y) v) (w).sourceMeasure :=
  NormalizedOneFormMetricOperator.scalar_integrable d₀ _ φ hφ hc v

theorem ae_scalar_equation : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    ∀ (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),tsupport φ⊆(w).U →
      ∀ (v : CoefficientFiber rank), (∀ j,v j∈G.lie) →
      (∫ y,φ y*inner ℝ (value G c i hBU u O d t y) v ∂(w).sourceMeasure)+
      (∫ y,GeometricNormalizedMetricEquation.twoTerm G c i d φ hφ hc v
        (GeometricTemporalBallFields.nodeAt G c i hBU u O t).connection.curvature
        (GeometricTemporalBallFields.nodeAt G c i hBU u O t).connection.two y ∂(w).sourceMeasure)=0 := by
  filter_upwards [GeometricNormalizedMetricEquation.ae_all_tests G c i hBU d u O] with t ht
  intro φ hφ hc hs v hv
  have h := ht φ hφ hc hs v hv
  change (∫ y,GeometricNormalizedMetricEquation.oneTerm G c i d φ hφ hc v
      (GeometricTemporalBallFields.forcing G c i hBU u O t) y ∂(w).sourceMeasure)+
    (∫ y,GeometricNormalizedMetricEquation.twoTerm G c i d φ hφ hc v
      (GeometricTemporalBallFields.nodeAt G c i hBU u O t).connection.curvature
      (GeometricTemporalBallFields.nodeAt G c i hBU u O t).connection.two y ∂(w).sourceMeasure)=0 at h
  rwa [one_integral G c i hBU u O d t φ hφ hc v] at h

end
end YangMillsUniqueness.Geometry.GeometricNormalizedForcing
