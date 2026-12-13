import YangMillsUniqueness.Geometry.GeometricTemporalMetricSpatialEquation
import YangMillsUniqueness.Analysis.ConstructedTemporalEvolutionFields

/-! The same constructed output has actual geometric forcing in L2 and
satisfies the curved spatial equation in its genuine transformed temporal
velocity minus the covariant derivative of its normalized generator. -/

namespace YangMillsUniqueness.Geometry.GeometricTemporalMetricEvolution
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open MetricPatchWeakPairing MetricPatchCovariantPairing GeometricTemporalBallFields
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 150000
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

theorem forcing_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    ConstructedTemporalEvolutionFields.forcing O t=forcing G c i hBU u O t := by
  filter_upwards [ConstructedTemporalEvolutionFields.forcing_ae O,
    RestrictedWeakTimePrimitive.velocity_ae (GeometricPhysicalBallPath.velocity_memLp G c i hBU u)] with t ht hv
  rw [hv] at ht
  exact ht

theorem forcing_memLp : MemLp (forcing G c i hBU u O) 2 (volume.restrict (Icc (0 : ℝ) T)) :=
  MemLp.ae_eq (forcing_ae G c i hBU u O) (Lp.memLp (ConstructedTemporalEvolutionFields.forcing O))

theorem norm_forcing_class : ‖ConstructedTemporalEvolutionFields.forcing O‖=
    ‖(GeometricPhysicalBallPath.velocity_memLp G c i hBU u).toLp (GeometricPhysicalBallPath.velocity G c i hBU u)‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [forcing_ae G c i hBU u O,(GeometricPhysicalBallPath.velocity_memLp G c i hBU u).coeFn_toLp]
    with t hf hv
  rw [hf,norm_forcing G c i hBU u O t,hv]

theorem velocity_eq : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    O.temporal.velocity t=forcing G c i hBU u O t+ConstructedTemporalEvolutionFields.covariant O t := by
  filter_upwards [ConstructedTemporalEvolutionFields.velocity_eq O,forcing_ae G c i hBU u O] with t hv hf
  rwa [hf] at hv

theorem ae_evolution_equation {K : Set Domain} (hK : IsCompact K) (hKB : K⊆ball b r) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), ∀ (f : Domain → CoefficientFiber rank)
      (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun x => f x j)) (hc : HasCompactSupport f),
      tsupport f⊆K → (∀ x j, f x j∈G.lie) →
      onePair (GeometricBallSmoothEquation.patch G c i hBU)
        (O.temporal.velocity t-ConstructedTemporalEvolutionFields.covariant O t)
        (CompactSmoothOneFormLp.value (domainMeasure (ball b r)) f hf hc 2)+
      curvaturePair (GeometricBallSmoothEquation.patch G c i hBU) (nodeAt G c i hBU u O t).connection.curvature
        (CompactSmoothOneFormLp.derivative (domainMeasure (ball b r)) f hf hc)
        (nodeAt G c i hBU u O t).connection.two
        (CompactSmoothOneFormLp.value (domainMeasure (ball b r)) f hf hc ∞)=0 := by
  have hv := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self) (velocity_eq G c i hBU u O)
  filter_upwards [hv,GeometricTemporalMetricSpatialEquation.ae_spatial_equation G c i hBU u O hK hKB] with t hv he
  intro f hf hc hs hl
  have hv' : O.temporal.velocity t-ConstructedTemporalEvolutionFields.covariant O t=forcing G c i hBU u O t :=
    sub_eq_iff_eq_add.mpr hv
  rw [hv']
  exact he f hf hc hs hl

end
end YangMillsUniqueness.Geometry.GeometricTemporalMetricEvolution
