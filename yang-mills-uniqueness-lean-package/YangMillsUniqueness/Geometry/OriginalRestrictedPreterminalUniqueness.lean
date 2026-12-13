import YangMillsUniqueness.Geometry.OriginalPhysicalTemporalRealization
import YangMillsUniqueness.Geometry.OriginalGaugeNativeWeakCurvature
import YangMillsUniqueness.Geometry.OriginalWeakFlowTransfer
import YangMillsUniqueness.Geometry.OriginalRawSourceWitness
import YangMillsUniqueness.Geometry.GlobalSourceModelUniqueness

/-! Honest original coefficient/weak-equation/source/particular-trace
data for the restricted pre-singular uniqueness class. Model, global
witness, canonical limiting gauge, curvature continuity and all desired
energy/comparison estimates are conclusions of separate constructions,
not fields of this data. Published Theorem2.3(i) itself DOES assume
physical curvature C0; the present constructive route omits that
redundant input rather than claiming its absence from the paper. -/
namespace YangMillsUniqueness.Geometry.OriginalRestrictedPreterminalUniqueness
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch CocycleWeakFlowSetting
open JointSmoothMetricCodifferentialTime GeometricFlowEquation
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

variable {rank : ℕ} {M Z ι A : Type*}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [TopologicalSpace Z] [Fintype A]
  (G : ClosedMatrixGroup rank) (proj : Z→M) (d : PrincipalBundleAtlas.Data (ι := ι) G proj)
local notation "c" => PrincipalBundleAtlas.cocycle G proj d
variable (atlas : PrincipalAtlasFiniteRefinement.Atlas G (PrincipalBundleAtlas.cocycle G proj d) A)

/-- The honest original raw fields, before any finite-curvature lift. -/
structure RawFields where
  coefficient : ℝ→Coefficient G c
  velocity : ℝ→Coefficient G c
  weakCurvature : ℝ→Curvature G c

/-- Genuine original coefficient time regularity and initial trace. -/
structure TimeFields (z0 : Initial G (PrincipalBundleAtlas.cocycle G proj d)) (T : ℝ)
    (raw : RawFields G proj d) where
  coefficient_continuous : ContinuousOn raw.coefficient (Icc 0 T)
  velocity_memLp : MemLp raw.velocity 2 (volume.restrict (Icc 0 T))
  weak_time_derivative : HasGeometricTimeDerivative G c raw.coefficient raw.velocity T
  initial_coefficient : raw.coefficient 0=CocycleIntrinsicL2Space.h1Coefficient G c z0

/-- The actual original good-time curvature graph and weak flow PDE. -/
structure WeakFields (T : ℝ) (raw : RawFields G proj d) where
  weak_curvature : ∀ᵐ t∂volume.restrict (Icc 0 T),
    CocycleCurvatureGraphLift.HasWeakCurvature G c (raw.coefficient t) (raw.weakCurvature t)
  distributional_flow : DistributionalFlow G c raw.coefficient raw.weakCurvature T

structure FlowFields (z0 : Initial G (PrincipalBundleAtlas.cocycle G proj d)) (T : ℝ)
    extends RawFields G proj d where
  timeData : TimeFields G proj d z0 T toRawFields
  weakData : WeakFields G proj d T toRawFields

/-- The GIVEN classical source and fixed original weak gauge graphs. -/
structure SourceFields (T : ℝ) where
  source : OriginalPrincipalSmoothSourceDifference.Data G c (Ioo 0 T)
  sourceYangMills : ∀ i : Index G c,
    SourceYangMills (OriginalSmoothSourceConnection.localPotential G c source i)
      (U := Ioo 0 T×ˢ(CompactBundleCover.patches i).U) (metric (CompactBundleCover.centers i))
  fixedGauge : ∀ x : M,CocycleCanonicalFrames.Ambient G c x
  fixedGauge_proper : ∀ᵐ x∂RiemannianVolume.volume,(show MatrixFiber rank from fixedGauge x)∈G.carrier
  fixedGaugeGraph : ∀ j : A,WeakSobolevClosed.weakGraph (rank := rank) (atlas.patches j).U
  fixedGaugeGraph_value : ∀ j,MatrixH1Restriction.value (atlas.patches j).U (fixedGaugeGraph j)
    =ᵐ[domainMeasure (atlas.patches j).U] fun y=>
      ((CocycleAdjointBundles.ambientCore G c).localTriv (atlas.frameIndex j)).continuousLinearMapAt ℝ
        ((chartAt Domain (atlas.centers j)).symm y)
        (fixedGauge ((chartAt Domain (atlas.centers j)).symm y))

/-- The PARTICULAR original smooth-gauge and connection-trace sequence,
with the SAME smooth gauge in BOTH literal graph incidences. -/
structure TraceFields (z0 : Initial G (PrincipalBundleAtlas.cocycle G proj d)) (T : ℝ)
    (S : SourceFields G proj d atlas T) where
  smoothGauge : ℕ→PrincipalGaugeOriginalClassification.Automorphism G proj d
  smoothGauge_smooth : ∀ k,PrincipalGaugeSmoothRealization.Smooth G proj d (smoothGauge k)
  gaugeGraph : ℕ→∀ j : A,WeakSobolevClosed.weakGraph (rank := rank) (atlas.patches j).U
  gaugeGraph_value : ∀ k j,MatrixH1Restriction.value (atlas.patches j).U (gaugeGraph k j)
    =ᵐ[domainMeasure (atlas.patches j).U] fun y=>
      PrincipalGaugeSmoothRealization.coefficient G proj d (smoothGauge k) (atlas.frameIndex j)
        ((chartAt Domain (atlas.centers j)).symm y)
  traceTime : ℕ→ℝ
  traceTime_mem : ∀ k,traceTime k∈Ioo 0 T
  traceGraph : ℕ→∀ j : A,OneFormH1Space.Space (rank := rank) (atlas.patches j).U
  traceGraph_value : ∀ k j,∀ᵐ y∂domainMeasure (atlas.patches j).U,∀ n : Fin 4,
    OneFormH1Space.value (atlas.patches j).U (traceGraph k j) y n=
      OriginalSmoothPrincipalPullback.potential G proj d (smoothGauge k) S.source (traceTime k)
        (atlas.frameIndex j) ((chartAt Domain (atlas.centers j)).symm y)
        (frame (atlas.centers j) ((chartAt Domain (atlas.centers j)).symm y) n)-
      OriginalPrincipalReference.potential G c (atlas.frameIndex j) (atlas.centers j) y n
  gaugeGraph_tendsto : ∀ j,Tendsto (fun k=>gaugeGraph k j) atTop (𝓝 (S.fixedGaugeGraph j))
  traceGraph_tendsto : ∀ j,Tendsto (fun k=>traceGraph k j) atTop
    (𝓝 (OriginalConnectionH1Convergence.originalGraph G c atlas z0 j))
  traceTime_tendsto : Tendsto traceTime atTop (𝓝 0)

/-- EXACT original hypotheses, factored only to check with default
limits. Initial H1 CONNECTION data z0 remain; no derived object is input. -/
structure Data (z0 : Initial G (PrincipalBundleAtlas.cocycle G proj d)) (T : ℝ)
    extends FlowFields G proj d z0 T where
  sourceData : SourceFields G proj d atlas T
  trace : TraceFields G proj d atlas z0 T sourceData
  originalEquation : ∀ t∈Ioo 0 T,
    OriginalGaugeNativeWeakCurvature.OriginalEquation G proj d atlas sourceData.fixedGaugeGraph sourceData.source
      (coefficient t) (t := t)

/-- The positive source trace times already force positive lifespan. -/
theorem time_pos {z0 : Initial G c} {T : ℝ} (D : Data G proj d atlas z0 T) : 0<T :=
  (D.trace.traceTime_mem 0).1.trans (D.trace.traceTime_mem 0).2

variable
  [MeasurableSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]
  [BorelSpace (TotalSpace (MatrixFiber rank)
    (CocycleCanonicalFrames.Ambient G (PrincipalBundleAtlas.cocycle G proj d)))]

/-- The actual original data construct BOTH the prefix Model and its
faithful global witness; neither object nor any derived estimate is input. -/
theorem exists_prefix_witness {z0 : Initial G c} {T : ℝ} (D : Data G proj d atlas z0 T)
    {S : ℝ} (hS : 0<S) (hST : S<T) :
    ∃ u : Model.StruweTemporalSolution (setting G c) z0 S,
      ∃ _U : GlobalSourceWeightedRealization.Witness G c u,u.velocity=D.velocity ∧
        ∀ t,t∈Icc 0 S→(setting G c).coefficient (u.connection t)=D.coefficient t :=
  OriginalRawSourceWitness.exists_temporal_solution_and_witness_on_prefix
    G proj d atlas D.sourceData.source D.trace.smoothGauge D.trace.smoothGauge_smooth
    D.trace.gaugeGraph D.trace.gaugeGraph_value D.trace.traceTime D.trace.traceTime_mem
    D.trace.traceGraph D.trace.traceGraph_value D.sourceData.fixedGauge D.sourceData.fixedGauge_proper
    D.sourceData.fixedGaugeGraph D.sourceData.fixedGaugeGraph_value D.trace.gaugeGraph_tendsto z0
    D.trace.traceGraph_tendsto D.coefficient D.velocity D.weakCurvature D.originalEquation
    D.trace.traceTime_tendsto D.sourceData.sourceYangMills
    D.timeData.coefficient_continuous D.timeData.velocity_memLp D.timeData.weak_time_derivative
    D.timeData.initial_coefficient D.weakData.weak_curvature D.weakData.distributional_flow hS hST

/-- Two honest original data with the SAME initial H1 connection have
identical raw physical coefficients at every preterminal time. -/
theorem coefficient_eq {z0 : Initial G c} {T : ℝ} (D E : Data G proj d atlas z0 T)
    {t : ℝ} (ht : t∈Ico 0 T) : D.coefficient t=E.coefficient t := by
  let S := (t+T)/2
  have hS : 0<S := by dsimp only [S];linarith [time_pos G proj d atlas D,ht.1]
  have hST : S<T := by dsimp only [S];linarith [ht.2]
  have htS : t∈Ico 0 S := ⟨ht.1,by dsimp only [S];linarith [ht.2]⟩
  obtain ⟨u,U,_hu,hua⟩ := exists_prefix_witness G proj d atlas D hS hST
  obtain ⟨v,V,_hv,hva⟩ := exists_prefix_witness G proj d atlas E hS hST
  have he := GlobalSourceModelUniqueness.connection_eq G c u v U V hS htS
  exact (hua t ⟨ht.1,htS.2.le⟩).symm.trans
    ((congrArg (setting G c).coefficient he).trans (hva t ⟨ht.1,htS.2.le⟩))

/-- The original weak-curvature representatives agree at their actual
AE good times; no equality at arbitrary exceptional times is asserted. -/
theorem weakCurvature_ae_eq {z0 : Initial G c} {T : ℝ} (D E : Data G proj d atlas z0 T) :
    D.weakCurvature=ᵐ[volume.restrict (Ico 0 T)] E.weakCurvature := by
  have hc : D.coefficient=ᵐ[volume.restrict (Ico 0 T)] E.coefficient := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    exact coefficient_eq G proj d atlas D E ht
  exact OriginalWeakFlowTransfer.curvature_ae_of_graphs G c hc
    (D.weakData.weak_curvature.filter_mono (ae_mono (Measure.restrict_mono_set volume Ico_subset_Icc_self)))
    (E.weakData.weak_curvature.filter_mono (ae_mono (Measure.restrict_mono_set volume Ico_subset_Icc_self)))

end
end YangMillsUniqueness.Geometry.OriginalRestrictedPreterminalUniqueness
