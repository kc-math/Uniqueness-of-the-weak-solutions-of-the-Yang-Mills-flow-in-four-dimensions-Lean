import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureSignedRate
import YangMillsUniqueness.Geometry.ConstructedMetricRelativeDivergence
import YangMillsUniqueness.Geometry.MetricCutoffForcingPair
import YangMillsUniqueness.Geometry.GeometricTemporalMetricForcing

/-! The actual two-flow metric curvature energy forcing contribution
is negative twice the SAME localized physical forcing norm, plus the
exact connection and differentiated-cutoff errors. All identifications
come from the constructed outputs and geometric weak flow equation. -/
namespace YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureForcingDissipation
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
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
  {q : M} (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r)
  (hpositiveU : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hpositiveV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU v t))
  (hr : 0<r)



local notation "χ" => GeometricCommonPhysicalCurvatureCutoff.cutoff G c i hBU u v U V d
local notation "parent" => CompactBundleCover.patches i
local notation "s" => GeometricBallSmoothEquation.patch G c i hBU
local notation "μ" => domainMeasure (ball b r)
local notation "ν" => volume.restrict (Ioo (0 : ℝ) T)

def forcingDifference (t : ℝ) : NativeCurvatureDualPairing.NativeOne rank b r :=
  ConstructedTemporalEvolutionFields.forcing U t-ConstructedTemporalEvolutionFields.forcing V t

theorem forcingDifference_memLp : MemLp (forcingDifference G c i hBU u v U V) 2
    (volume.restrict (Icc (0 : ℝ) T)) :=
  (Lp.memLp (ConstructedTemporalEvolutionFields.forcing U)).sub
    (Lp.memLp (ConstructedTemporalEvolutionFields.forcing V))

def relativeDivergence (t : ℝ) : NativeCurvatureDualPairing.NativeOne rank b r :=
  ConstructedMetricRelativeDivergence.relative U V hpositiveU hpositiveV hr parent hBU t

def connectionErrorField (t : ℝ) : NativeCurvatureDualPairing.NativeOne rank b r :=
  ConstructedMetricRelativeDivergence.error U V hpositiveV hr parent hBU t

def weightedForcingDifference (t : ℝ) : NativeCurvatureDualPairing.NativeOne rank b r :=
  MetricPatchWeakPairing.oneOperator (V := MatrixFiber rank) s (forcingDifference G c i hBU u v U V t)

theorem ae_relative_divergence : ∀ᵐ t ∂ν,relativeDivergence G c i hBU u v U V hpositiveU hpositiveV hr t=
    weightedForcingDifference G c i hBU u v U V t-
      connectionErrorField G c i hBU u v U V hpositiveV hr t := by
  have hfU := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
    (GeometricTemporalMetricEvolution.forcing_ae G c i hBU u U)
  have hfV := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
    (GeometricTemporalMetricEvolution.forcing_ae G c i hBU v V)
  filter_upwards [hfU,hfV,
    GeometricTemporalMetricForcing.ae_weighted_forcing_eq_divergence G c i hBU u U hpositiveU hr,
    GeometricTemporalMetricForcing.ae_weighted_forcing_eq_divergence G c i hBU v V hpositiveV hr] with t hfU hfV hU hV
  have h₁ : MetricPatchWeakPairing.oneOperator (V := MatrixFiber rank) s (ConstructedTemporalEvolutionFields.forcing U t)=
      ConstructedMetricRelativeDivergence.first U hpositiveU hr parent hBU t := by
    rw [hfU]
    exact hU
  have h₂ : MetricPatchWeakPairing.oneOperator (V := MatrixFiber rank) s (ConstructedTemporalEvolutionFields.forcing V t)=
      ConstructedMetricRelativeDivergence.second V hpositiveV hr parent hBU t := by
    rw [hfV]
    exact hV
  change ConstructedMetricRelativeDivergence.relative U V hpositiveU hpositiveV hr parent hBU t=_
  rw [ConstructedMetricRelativeDivergence.relative_eq]
  have hw : weightedForcingDifference G c i hBU u v U V t=
      ConstructedMetricRelativeDivergence.first U hpositiveU hr parent hBU t-
        ConstructedMetricRelativeDivergence.second V hpositiveV hr parent hBU t := by
    change MetricPatchWeakPairing.oneOperator (V := MatrixFiber rank) s
      (ConstructedTemporalEvolutionFields.forcing U t-ConstructedTemporalEvolutionFields.forcing V t)=_
    rw [map_sub,h₁,h₂]
  rw [hw]
  rfl

def cutoffOperator : NativeCurvatureDualPairing.NativeOne rank b r →L[ℝ]
    NativeCurvatureDualPairing.NativeOne rank b r :=
  SmoothBallMultiplier.multiply b r χ (χ).continuous

def localForcing (t : ℝ) : NativeCurvatureDualPairing.NativeOne rank b r :=
  cutoffOperator G c i hBU u v U V d (forcingDifference G c i hBU u v U V t)

def dissipation (t : ℝ) : ℝ :=
  MetricPatchWeakPairing.onePair s (localForcing G c i hBU u v U V d t) (localForcing G c i hBU u v U V d t)

def connectionError (t : ℝ) : ℝ := ∫ x,χ x^2*inner ℝ (forcingDifference G c i hBU u v U V t x)
  (connectionErrorField G c i hBU u v U V hpositiveV hr t x) ∂μ

def cutoffError (t : ℝ) : ℝ := ∫ x,MetricCurvatureSignedRate.cutoff parent hBU χ
  (fun j k => ConstructedCovariantCurvatureDifference.value U V j k t)
    (forcingDifference G c i hBU u v U V t) x ∂μ

def forcingRate (t : ℝ) : ℝ :=
  GeometricPhysicalCurvatureSignedRate.pairedRate G c i hBU u v U V d hpositiveU hpositiveV hr
    (forcingDifference G c i hBU u v U V t) t

theorem ae_forcing_rate_eq : ∀ᵐ t ∂ν,forcingRate G c i hBU u v U V d hpositiveU hpositiveV hr t=
    -2*dissipation G c i hBU u v U V d t+
      2*connectionError G c i hBU u v U V d hpositiveV hr t-4*cutoffError G c i hBU u v U V d t := by
  filter_upwards [ae_relative_divergence G c i hBU u v U V hpositiveU hpositiveV hr,
    ae_restrict_mem measurableSet_Ioo] with t hrel ht
  have hmain := MetricCutoffForcingPair.weighted_divergence_eq parent hBU χ (χ).continuous
    (forcingDifference G c i hBU u v U V t)
    (relativeDivergence G c i hBU u v U V hpositiveU hpositiveV hr t)
    (connectionErrorField G c i hBU u v U V hpositiveV hr t) hrel
  rw [forcingRate,GeometricPhysicalCurvatureSignedRate.pairedRate_eq_negative_divergence G c i hBU u v U V d
    hpositiveU hpositiveV hr ⟨ht.1,ht.2.le⟩]
  change -2*(∫ x,χ x^2*inner ℝ (forcingDifference G c i hBU u v U V t x)
    (relativeDivergence G c i hBU u v U V hpositiveU hpositiveV hr t x) ∂μ)-_= _
  rw [hmain]
  change -2*(dissipation G c i hBU u v U V d t-connectionError G c i hBU u v U V d hpositiveV hr t)-
    4*cutoffError G c i hBU u v U V d t=_
  ring

theorem dissipation_bounds (t : ℝ) :
    ((s).densityLower/(s).traceBound)*‖localForcing G c i hBU u v U V d t‖^2≤dissipation G c i hBU u v U V d t ∧
      dissipation G c i hBU u v U V d t≤((s).densityUpper*(s).inverseTraceBound)*‖localForcing G c i hBU u v U V d t‖^2 :=
  MetricCutoffForcingPair.energy_bounds parent hBU χ (χ).continuous _

theorem dissipation_nonneg (t : ℝ) : 0≤dissipation G c i hBU u v U V d t :=
  MetricCutoffForcingPair.energy_nonneg parent hBU χ (χ).continuous _

theorem localForcing_memLp : MemLp (localForcing G c i hBU u v U V d) 2
    (volume.restrict (Icc (0 : ℝ) T)) := by
  exact (cutoffOperator G c i hBU u v U V d).comp_memLp'
    (forcingDifference_memLp G c i hBU u v U V)

theorem dissipation_integrable : IntegrableOn (dissipation G c i hBU u v U V d) (Icc 0 T) := by
  let hm := localForcing_memLp G c i hBU u v U V d
  let Q := hm.toLp (localForcing G c i hBU u v U V d)
  let L : NativeCurvatureDualPairing.NativeOne rank b r →L[ℝ]
      NativeCurvatureDualPairing.NativeOne rank b r := MetricPatchWeakPairing.oneOperator (V := MatrixFiber rank) s
  apply (L2.integrable_inner (𝕜 := ℝ) Q (L.compLpL 2 _ Q)).congr
  filter_upwards [hm.coeFn_toLp,L.coeFn_compLpL Q] with t hq hL
  rw [hL,hq]
  rfl

theorem connection_integrable (t : ℝ) : Integrable (fun x => χ x^2*
    inner ℝ (forcingDifference G c i hBU u v U V t x)
      (connectionErrorField G c i hBU u v U V hpositiveV hr t x)) μ :=
  MetricCutoffForcingPair.weighted_inner_integrable parent hBU χ (χ).continuous _ _

theorem cutoff_integrable (t : ℝ) : Integrable (MetricCurvatureSignedRate.cutoff parent hBU χ
    (fun j k => ConstructedCovariantCurvatureDifference.value U V j k t)
      (forcingDifference G c i hBU u v U V t)) μ :=
  MetricCurvatureSignedRate.cutoff_integrable parent hBU χ _ _

end
end YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureForcingDissipation
