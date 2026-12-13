import YangMillsUniqueness.Geometry.GeometricPhysicalHodgeCutoffData
import YangMillsUniqueness.Geometry.WeightedForcingScalarPullback
import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureForcingDissipation
import YangMillsUniqueness.Geometry.GeometricNormalizedDifferenceFlux

/-! The actual physical energy cutoff yields the same localized forcing
in the fixed common Hodge window. Its normalized L2 norm is controlled
by the SAME physical forcing dissipation, with no cutoff hypotheses. -/
namespace YangMillsUniqueness.Geometry.GeometricLocalizedForcingDissipation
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
local notation "e" => ConstructedCommonHodgeWindow.inner U V d (1/64 : ℝ)
local notation "w" => NormalizedChartTransitionWindow.window e
local notation "d₁" => GeometricPhysicalHodgeCutoffData.datum G c i hBU u v U V d
local notation "φ" => GeometricPhysicalHodgeCutoffData.energyCutoff G c i hBU u v U V d
local notation "ψ" => GeometricPhysicalHodgeCutoffData.normalizedCutoff G c i hBU u v U V d
local notation "s" => GeometricBallSmoothEquation.patch G c i hBU
local notation "Q" => GeometricPhysicalCurvatureForcingDissipation.forcingDifference G c i hBU u v U V
local notation "D" => GeometricPhysicalCurvatureForcingDissipation.dissipation G c i hBU u v U V d₁

def scalarOperator : Lp (CoefficientFiber rank) 2 (w).sourceMeasure →L[ℝ]
    Lp (CoefficientFiber rank) 2 (volume : Measure Domain) :=
  LocalizedNormalizedForcingBound.localizedOperator e
    (GeometricPhysicalHodgeCutoffData.normalizedCutoff_smooth G c i hBU u v U V d)
    (fun y _ => GeometricPhysicalHodgeCutoffData.normalizedCutoff_norm_le_one G c i hBU u v U V d y)

def normalizedForcing (t : ℝ) : Lp (CoefficientFiber rank) 2 (volume : Measure Domain) :=
  scalarOperator G c i hBU u v U V d (NormalizedOneFormMetricOperator.weightedPull e (Q t))

theorem forcingDifference_eq (t : ℝ) :
    Q t=GeometricNormalizedDifferenceFlux.forcingDifference G c i hBU u v U V t := rfl

theorem physicalCutoff_eq (t : ℝ) :
    SmoothBallMultiplier.multiply b r φ (φ).continuous (Q t)=
      GeometricPhysicalCurvatureForcingDissipation.localForcing G c i hBU u v U V d₁ t := rfl

theorem scalarOperator_eq_extension
    (X : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) :
    scalarOperator G c i hBU u v U V d (NormalizedOneFormMetricOperator.weightedPull e X)=
      LpZeroExtensionLinear.map volume (w).U (w).open_patch.measurableSet 2
        (NormalizedOneFormMetricOperator.weightedPull e
          (SmoothBallMultiplier.multiply b r φ (φ).continuous X)) := by
  unfold scalarOperator
  exact WeightedForcingScalarPullback.localizedOperator_eq_extension e φ
    (fun _ hy => GeometricPhysicalHodgeCutoffData.normalizedCutoff_eq G c i hBU u v U V d hy)
    (GeometricPhysicalHodgeCutoffData.normalizedCutoff_smooth G c i hBU u v U V d)
    (GeometricPhysicalHodgeCutoffData.normalizedCutoff_support G c i hBU u v U V d)
    (fun y _ => GeometricPhysicalHodgeCutoffData.normalizedCutoff_norm_le_one G c i hBU u v U V d y)
    X

theorem scalarOperator_sq_norm_le
    (X : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) :
    ‖scalarOperator G c i hBU u v U V d (NormalizedOneFormMetricOperator.weightedPull e X)‖^2≤
      ‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) e‖^2*
        ‖SmoothBallMultiplier.multiply b r φ (φ).continuous X‖^2 := by
  unfold scalarOperator
  exact WeightedForcingScalarPullback.sq_norm_localizedOperator_le e φ
    (fun _ hy => GeometricPhysicalHodgeCutoffData.normalizedCutoff_eq G c i hBU u v U V d hy)
    (GeometricPhysicalHodgeCutoffData.normalizedCutoff_smooth G c i hBU u v U V d)
    (GeometricPhysicalHodgeCutoffData.normalizedCutoff_support G c i hBU u v U V d)
    (fun y _ => GeometricPhysicalHodgeCutoffData.normalizedCutoff_norm_le_one G c i hBU u v U V d y)
    X

theorem normalizedForcing_eq_extension (t : ℝ) :
    normalizedForcing G c i hBU u v U V d t=
      LpZeroExtensionLinear.map volume (w).U (w).open_patch.measurableSet 2
        (NormalizedOneFormMetricOperator.weightedPull e
          (GeometricPhysicalCurvatureForcingDissipation.localForcing G c i hBU u v U V d₁ t)) := by
  change scalarOperator G c i hBU u v U V d
    (NormalizedOneFormMetricOperator.weightedPull e (Q t))=_
  refine (scalarOperator_eq_extension G c i hBU u v U V d (Q t)).trans ?_
  exact congrArg
    (fun X : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)) =>
      LpZeroExtensionLinear.map volume (w).U (w).open_patch.measurableSet 2
        (NormalizedOneFormMetricOperator.weightedPull e X))
    (physicalCutoff_eq G c i hBU u v U V d t)

theorem norm_normalizedForcing_sq_le (t : ℝ) :
    ‖normalizedForcing G c i hBU u v U V d t‖^2≤
      ‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) e‖^2*
        ‖GeometricPhysicalCurvatureForcingDissipation.localForcing G c i hBU u v U V d₁ t‖^2 := by
  rw [normalizedForcing]
  have he := scalarOperator_sq_norm_le G c i hBU u v U V d (Q t)
  rw [physicalCutoff_eq] at he
  exact he

def coercivity : ℝ := (s).densityLower/(s).traceBound

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem coercivity_pos : 0<coercivity G c i hBU :=
  div_pos (s).densityLower_pos (s).traceBound_pos

def constant : ℝ :=
  (1+‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) e‖^2)/coercivity G c i hBU

theorem constant_pos : 0<constant G c i hBU u v U V d :=
  div_pos (by positivity) (coercivity_pos G c i hBU)

theorem constant_nonneg : 0≤constant G c i hBU u v U V d :=
  (constant_pos G c i hBU u v U V d).le

theorem constant_mul_coercivity :
    constant G c i hBU u v U V d*coercivity G c i hBU=
      1+‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) e‖^2 := by
  unfold constant
  exact div_mul_cancel₀ _ (coercivity_pos G c i hBU).ne'

theorem norm_sq_le_dissipation (t : ℝ) :
    ‖normalizedForcing G c i hBU u v U V d t‖^2≤constant G c i hBU u v U V d*D t := by
  have hd := (GeometricPhysicalCurvatureForcingDissipation.dissipation_bounds G c i hBU u v U V d₁ t).1
  calc
    _ ≤ ‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) e‖^2*
        ‖GeometricPhysicalCurvatureForcingDissipation.localForcing G c i hBU u v U V d₁ t‖^2 :=
      norm_normalizedForcing_sq_le G c i hBU u v U V d t
    _ ≤ (1+‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) e‖^2)*
        ‖GeometricPhysicalCurvatureForcingDissipation.localForcing G c i hBU u v U V d₁ t‖^2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = constant G c i hBU u v U V d*(coercivity G c i hBU*
        ‖GeometricPhysicalCurvatureForcingDissipation.localForcing G c i hBU u v U V d₁ t‖^2) := by
      rw [←mul_assoc,constant_mul_coercivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (constant_nonneg G c i hBU u v U V d)

theorem dissipation_nonneg (t : ℝ) : 0≤D t :=
  GeometricPhysicalCurvatureForcingDissipation.dissipation_nonneg G c i hBU u v U V d₁ t

theorem normalizedForcing_memLp : MemLp (normalizedForcing G c i hBU u v U V d) 2
    (volume.restrict (Icc (0 : ℝ) T)) := by
  have hp :=
    (GeometricPhysicalCurvatureForcingDissipation.forcingDifference_memLp G c i hBU u v U V).continuousLinearMap_comp
      (NormalizedOneFormMetricOperator.weightedPull e)
  exact hp.continuousLinearMap_comp (scalarOperator G c i hBU u v U V d)

theorem norm_sq_integrable : IntegrableOn (fun t => ‖normalizedForcing G c i hBU u v U V d t‖^2)
    (Icc 0 T) :=
  (normalizedForcing_memLp G c i hBU u v U V d).norm.integrable_sq

theorem dissipation_integrable : IntegrableOn D (Icc 0 T) :=
  GeometricPhysicalCurvatureForcingDissipation.dissipation_integrable G c i hBU u v U V d₁

theorem bound_integrable : IntegrableOn (fun t => constant G c i hBU u v U V d*D t) (Icc 0 T) :=
  (dissipation_integrable G c i hBU u v U V d).const_mul _

theorem integral_norm_sq_le :
    (∫ t in Icc (0 : ℝ) T, ‖normalizedForcing G c i hBU u v U V d t‖^2)≤
      constant G c i hBU u v U V d*(∫ t in Icc (0 : ℝ) T, D t) := by
  have he := integral_mono (norm_sq_integrable G c i hBU u v U V d)
    (bound_integrable G c i hBU u v U V d)
    (norm_sq_le_dissipation G c i hBU u v U V d)
  simpa only [integral_const_mul] using he

end
end YangMillsUniqueness.Geometry.GeometricLocalizedForcingDissipation
