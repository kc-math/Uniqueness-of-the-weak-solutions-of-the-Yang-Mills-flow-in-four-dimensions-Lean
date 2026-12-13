import YangMillsUniqueness.Geometry.MetricFluxForcingIdentification
import YangMillsUniqueness.Geometry.GeometricTemporalMetricFlux
import YangMillsUniqueness.Spatial.InteriorBallCommonTests

/-! The SAME actual geometric temporal forcing equals the constructed
metric flux divergence at almost every interior time. A countable
compact interior exhaustion supplies a common time set for every actual
compact proper-Lie spatial test. No forcing identity is an input. -/

namespace YangMillsUniqueness.Geometry.GeometricTemporalMetricForcing
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open GeometricTemporalBallFields
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 180000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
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
local notation "μ" => domainMeasure (ball b r)
local notation "s" => GeometricBallSmoothEquation.patch G c i hBU

theorem physical_velocity_mem_lie (t : ℝ) : ∀ᵐ x ∂μ,∀ j,GeometricPhysicalBallPath.velocity G c i hBU u t x j∈G.lie := by
  filter_upwards [OpenBallRestriction.map_ae hBU 2 (CocycleIntrinsicL2Space.localValue G c i (u.velocity t)),
    OpenBallRestriction.transfer_ae hBU (CocycleIntrinsicL2Space.localValue_ae_lie G c (u.velocity t) i)] with x he hl
  change GeometricPhysicalBallPath.velocity G c i hBU u t x=_ at he
  rw [he]
  exact hl

theorem forcing_mem_lie (t : ℝ) : ∀ᵐ x ∂μ,∀ j,forcing G c i hBU u O t x j∈G.lie := by
  filter_upwards [FixedOrthogonalConjugation.coefficient_ae (nodeAt G c i hBU u O t).gauge.val
      (nodeAt G c i hBU u O t).orthogonal.property (GeometricPhysicalBallPath.velocity G c i hBU u t),
    (nodeAt G c i hBU u O t).gauge.property,physical_velocity_mem_lie G c i hBU u t] with x he hG hv
  change forcing G c i hBU u O t x=_ at he
  rw [he]
  intro j
  change MatrixFiber.transpose ((nodeAt G c i hBU u O t).gauge.val x)*
    GeometricPhysicalBallPath.velocity G c i hBU u t x j*(nodeAt G c i hBU u O t).gauge.val x∈G.lie
  simpa only [ClosedMatrixGroup.conjugate,MatrixFiber.transpose_transpose] using
    G.conjugate_mem (G.transpose_mem hG) (hv j)

theorem ae_all_spatial_tests (hr : 0<r) : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    ∀ (f : Domain → CoefficientFiber rank)
      (hf : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (fun x => f x j)) (hc : HasCompactSupport f),
      tsupport f⊆ball b r → (∀ x j,f x j∈G.lie) →
      GeometricTemporalMetricSpatialEquation.testExpression G c i hBU u O f hf hc t=0 := by
  filter_upwards [ae_all_iff.mpr (fun n => GeometricTemporalMetricSpatialEquation.ae_spatial_equation G c i hBU u O
    (InteriorBallCommonTests.compact b r n) (InteriorBallCommonTests.subset hr n))] with t ht
  intro f hf hc hs hl
  obtain ⟨n,hn⟩ := InteriorBallCommonTests.exists_superset (isClosed_tsupport f) hs
  exact ht n f hf hc hn hl

variable (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU u t)) (hr : 0<r)

theorem ae_weighted_forcing_eq_divergence : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    MetricPatchWeakPairing.oneOperator (V := MatrixFiber rank) s (forcing G c i hBU u O t)=
      GeometricTemporalMetricFlux.divergence G c i hBU u O hpositive hr t := by
  filter_upwards [ae_all_spatial_tests G c i hBU u O hr,ae_restrict_mem measurableSet_Ioo] with t ht hI
  have hp : t∈Ioc 0 T := ⟨hI.1,hI.2.le⟩
  let f := fun a b => ConstructedCurvatureGradientFields.value O a b t
  let D := fun a b => ConstructedCurvatureGradientFields.gradient O hpositive hr a b t
  let C := fun a b => ConstructedCurvatureGradientFields.covariant O hpositive hr a b t
  change MetricPatchWeakPairing.oneOperator (V := MatrixFiber rank) s (forcing G c i hBU u O t)=MetricCurvatureFlux.divergence s f C
  apply MetricFluxForcingIdentification.weighted_forcing_eq_divergence s G
    (nodeAt G c i hBU u O t).connection.curvature (nodeAt G c i hBU u O t).connection.two
    (forcing G c i hBU u O t) f D C
  · intro a b
    change ConstructedCurvatureGradientFields.value O a b t =ᵐ[μ] _
    rw [ConstructedCurvatureGradientFields.value_at O hp]
    exact ConstructedPositiveCurvatureRegularity.component_ae O a b t
  · exact ConstructedCurvatureLieFields.curvature_skew O t
  · exact fun a b => ConstructedCurvatureGradientFields.gradient_weak O hpositive hr a b t
  · intro a b
    change ConstructedCurvatureGradientFields.covariant O hpositive hr a b t =ᵐ[μ] _
    dsimp only [D,f]
    rw [ConstructedCurvatureGradientFields.value_at O hp]
    exact ConstructedCurvatureGradientFields.covariant_ae O hpositive hr hp a b
  · exact ConstructedCurvatureLieFields.connection_mem O t
  · exact forcing_mem_lie G c i hBU u O t
  · exact fun a b => ConstructedCurvatureLieFields.value_mem O hr a b t
  · exact fun a b => ConstructedCurvatureLieFields.covariant_mem O hpositive hr a b t
  · intro φ hφ hs hu l v hv
    exact ht (CompactSingleLieOneForm.field φ l v) (CompactSingleLieOneForm.smooth φ l v hφ)
      (CompactSingleLieOneForm.compact φ l v hs) ((CompactSingleLieOneForm.support_subset φ l v).trans hu)
      (CompactSingleLieOneForm.mem_lie φ l v G hv)

theorem ae_forcing_norm_le : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    ‖forcing G c i hBU u O t‖≤‖GeometricTemporalMetricFlux.divergence G c i hBU u O hpositive hr t‖/
      ((GeometricBallSmoothEquation.patch G c i hBU).densityLower/(GeometricBallSmoothEquation.patch G c i hBU).traceBound) := by
  filter_upwards [ae_weighted_forcing_eq_divergence G c i hBU u O hpositive hr] with t he
  have hb := MetricOneFormScalarTesting.norm_le_div_weighted s (forcing G c i hBU u O t)
  rwa [he] at hb

theorem divergence_memLp : MemLp (GeometricTemporalMetricFlux.divergence G c i hBU u O hpositive hr) 2
    (volume.restrict (Ioo (0 : ℝ) T)) := by
  have hq := (GeometricTemporalMetricEvolution.forcing_memLp G c i hBU u O).mono_measure
    (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
  exact MemLp.ae_eq (ae_weighted_forcing_eq_divergence G c i hBU u O hpositive hr)
    (hq.continuousLinearMap_comp (MetricPatchWeakPairing.oneOperator s))

def forcingClass : Lp (Lp (CoefficientFiber rank) 2 μ) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
  ((GeometricTemporalMetricEvolution.forcing_memLp G c i hBU u O).mono_measure
    (Measure.restrict_mono_set volume Ioo_subset_Icc_self)).toLp (forcing G c i hBU u O)

def physicalVelocityClass : Lp (Lp (CoefficientFiber rank) 2 μ) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
  ((GeometricPhysicalBallPath.velocity_memLp G c i hBU u).mono_measure
    (Measure.restrict_mono_set volume Ioo_subset_Icc_self)).toLp (GeometricPhysicalBallPath.velocity G c i hBU u)

def divergenceClass : Lp (Lp (CoefficientFiber rank) 2 μ) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
  (divergence_memLp G c i hBU u O hpositive hr).toLp (GeometricTemporalMetricFlux.divergence G c i hBU u O hpositive hr)

theorem forcingClass_ae : forcingClass G c i hBU u O =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] forcing G c i hBU u O :=
  MemLp.coeFn_toLp _

theorem divergenceClass_ae : divergenceClass G c i hBU u O hpositive hr =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
    GeometricTemporalMetricFlux.divergence G c i hBU u O hpositive hr := MemLp.coeFn_toLp _

theorem divergenceClass_eq : divergenceClass G c i hBU u O hpositive hr=
    (MetricPatchWeakPairing.oneOperator s).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T)) (forcingClass G c i hBU u O) := by
  apply Lp.ext
  filter_upwards [divergenceClass_ae G c i hBU u O hpositive hr,
    (MetricPatchWeakPairing.oneOperator s).coeFn_compLpL (forcingClass G c i hBU u O),
    forcingClass_ae G c i hBU u O,ae_weighted_forcing_eq_divergence G c i hBU u O hpositive hr]
      with t hD hOp hq he
  rw [hD,hOp,hq]
  exact he.symm

theorem norm_forcingClass : ‖forcingClass G c i hBU u O‖=‖physicalVelocityClass G c i hBU u‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  have hv : physicalVelocityClass G c i hBU u =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      GeometricPhysicalBallPath.velocity G c i hBU u := MemLp.coeFn_toLp _
  filter_upwards [forcingClass_ae G c i hBU u O,hv] with t hq hv
  rw [hq,hv,GeometricTemporalBallFields.norm_forcing G c i hBU u O t]

theorem norm_divergenceClass_le : ‖divergenceClass G c i hBU u O hpositive hr‖≤
    ‖MetricPatchWeakPairing.oneOperator (V := MatrixFiber rank) s‖*‖physicalVelocityClass G c i hBU u‖ := by
  rw [divergenceClass_eq,←norm_forcingClass G c i hBU u O]
  exact MetricOneFormScalarTesting.norm_compLpL_le
    (MetricPatchWeakPairing.oneOperator (V := MatrixFiber rank) s) 2 (volume.restrict (Ioo (0 : ℝ) T))
    (forcingClass G c i hBU u O)

end
end YangMillsUniqueness.Geometry.GeometricTemporalMetricForcing
