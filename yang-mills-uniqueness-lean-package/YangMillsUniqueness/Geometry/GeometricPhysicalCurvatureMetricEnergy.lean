import YangMillsUniqueness.Geometry.MetricCurvatureCutoffPairing
import YangMillsUniqueness.Geometry.GeometricNestedCurvatureCutoff
import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureDifferenceLocal
import YangMillsUniqueness.Analysis.HilbertTripleOperatorEnergy
import YangMillsUniqueness.Spatial.ScalarSobolevDuality

/-! The SAME actual common-cutoff curvature difference has a genuine
intrinsic metric energy identity. Its time test is constructed in H1
using the actual compact double inverse-metric coefficients. -/
namespace YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureMetricEnergy
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
private theorem scalar_energy_primitive {T t : ℝ} {E f g : ℝ → ℝ}
    (ht : t∈Icc 0 T) (hz : E 0=0) (he : E t-E 0=∫ a in 0..t,f a)
    (hfg : f =ᵐ[volume.restrict (Icc (0 : ℝ) T)] g) : E t=∫ a in Icc 0 t,g a := by
  rw [hz,sub_zero,intervalIntegral.integral_of_le ht.1,←integral_Icc_eq_integral_Ioc] at he
  exact he.trans (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht.2) hfg))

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



abbrev Pair := Fin 4×Fin 4
local notation "χ" => GeometricCommonPhysicalCurvatureCutoff.cutoff G c i hBU u v U V d
local notation "η" => GeometricNestedCurvatureCutoff.outer G c i hBU u v U V d
local notation "hχU" => GeometricCommonPhysicalCurvatureCutoff.support_left G c i hBU u v U V d
local notation "hχV" => GeometricCommonPhysicalCurvatureCutoff.support_right G c i hBU u v U V d
local notation "parent" => CompactBundleCover.patches i
local notation "s" => GeometricBallSmoothEquation.patch G c i hBU
local notation "C" => GeometricPhysicalCurvatureDifferenceLocal.curvature G c i hBU u v U V χ
local notation "P" => GeometricPhysicalCurvatureDifferenceLocal.path G c i hBU u v U V d χ hχU hχV hpositiveU hpositiveV hr
local notation "Q" => GeometricPhysicalCurvatureDifferenceLocal.spaceTimeClass G c i hBU u v U V d χ hχU hχV hpositiveU hpositiveV hr
local notation "R" => GeometricPhysicalCurvatureDifferenceLocal.rateClass G c i hBU u v U V d χ hχU hχV
local notation "raw" => GeometricPhysicalCurvatureDifferenceLocal.rate G c i hBU u v U V d χ hχU hχV

theorem outer_target : tsupport η⊆(chartAt Domain (CompactBundleCover.centers i)).target :=
  (GeometricNestedCurvatureCutoff.support_ball G c i hBU u v U V d).trans (hBU.trans (parent).patch_target)

def weight (α β : Pair) : GlobalSmoothScalarProduct.Data :=
  MetricCurvatureCoefficientData.data (CompactBundleCover.centers i) η
    (outer_target G c i hBU u v U V d) α.1 α.2 β.1 β.2

def multiplier (α β : Pair) : GlobalSobolevGraph.Value rank →L[ℝ] GlobalSobolevGraph.Value rank :=
  GlobalSmoothScalarProduct.value (weight G c i hBU u v U V d α β)

def test (α β : Pair) : GlobalSobolevGraph.Space rank →L[ℝ] GlobalSobolevGraph.Space rank :=
  GlobalSobolevScalarOperator.operator (weight G c i hBU u v U V d α β)

def componentEnergy (α β : Pair) (t : ℝ) : ℝ :=
  inner ℝ (C α.1 α.2 t) (multiplier G c i hBU u v U V d α β (C β.1 β.2 t))

def componentRate (α β : Pair) (t : ℝ) : ℝ :=
  raw α.1 α.2 t (test G c i hBU u v U V d α β (P β.1 β.2 t))+
    raw β.1 β.2 t (test G c i hBU u v U V d α β (P α.1 α.2 t))

def native (t : ℝ) : MetricPatchWeakPairing.TwoSpace (V := MatrixFiber rank) s :=
  MetricCurvatureCutoffPairing.native parent hBU χ (GeometricCurvatureTestTimeEvolution.difference G c i hBU u v U V t)

def energy (t : ℝ) : ℝ := MetricPatchWeakPairing.twoPair s (native G c i hBU u v U V d t) (native G c i hBU u v U V d t)

theorem native_ae (t : ℝ) : native G c i hBU u v U V d t =ᵐ[domainMeasure (ball b r)]
    fun x => χ x • GeometricCurvatureTestTimeEvolution.difference G c i hBU u v U V t x :=
  SmoothBallMultiplier.multiply_ae (V := HilbertCurvature.TensorFiber rank) b r χ (χ).continuous _

def rate (t : ℝ) : ℝ := (1/2 : ℝ)*∑ α : Pair,∑ β : Pair,componentRate G c i hBU u v U V d hpositiveU hpositiveV hr α β t

theorem componentEnergy_eq_pair (α β : Pair) (t : ℝ) : componentEnergy G c i hBU u v U V d α β t=
    MetricCurvatureCutoffPairing.pair χ η (outer_target G c i hBU u v U V d)
      (GeometricCurvatureTestTimeEvolution.difference G c i hBU u v U V t) α β := by
  exact congrArg₂ (fun (a b : GlobalSobolevGraph.Value rank) => inner ℝ a (multiplier G c i hBU u v U V d α β b))
    (GeometricPhysicalCurvatureDifferenceLocal.curvature_eq_cutoff_difference G c i hBU u v U V χ α.1 α.2 t)
    (GeometricPhysicalCurvatureDifferenceLocal.curvature_eq_cutoff_difference G c i hBU u v U V χ β.1 β.2 t)

theorem energy_eq_sum (t : ℝ) : energy G c i hBU u v U V d t=
    (1/2 : ℝ)*∑ α : Pair,∑ β : Pair,componentEnergy G c i hBU u v U V d α β t := by
  apply (MetricCurvatureCutoffPairing.sum_pair_eq_metric parent hBU χ η
    (GeometricCommonPhysicalCurvatureCutoff.support_ball G c i hBU u v U V d)
    (outer_target G c i hBU u v U V d)
    (fun _ hx => GeometricNestedCurvatureCutoff.one_on_energy_support G c i hBU u v U V d hx)
    (GeometricCurvatureTestTimeEvolution.difference G c i hBU u v U V t)).symm.trans
  congr 1
  apply Finset.sum_congr rfl
  intro α _
  exact Finset.sum_congr rfl (fun β _ => (componentEnergy_eq_pair G c i hBU u v U V d α β t).symm)

include hr in
theorem component_initial (α β : Pair) : componentEnergy G c i hBU u v U V d α β 0=0 := by
  change inner ℝ (C α.1 α.2 0) _=0
  rw [GeometricPhysicalCurvatureDifferenceLocal.curvature_initial G c i hBU u v U V χ hr,inner_zero_left]

include hr in
theorem energy_initial : energy G c i hBU u v U V d 0=0 := by
  rw [energy_eq_sum]
  simp only [component_initial G c i hBU u v U V d hr,Finset.sum_const_zero,mul_zero]

theorem component_rate_class_ae (α β : Pair) :
    (fun t => R α.1 α.2 t (test G c i hBU u v U V d α β (Q β.1 β.2 t))+
      R β.1 β.2 t (test G c i hBU u v U V d α β (Q α.1 α.2 t))) =ᵐ[
        volume.restrict (Icc (0 : ℝ) T)] componentRate G c i hBU u v U V d hpositiveU hpositiveV hr α β := by
  filter_upwards [GeometricPhysicalCurvatureDifferenceLocal.rateClass_ae G c i hBU u v U V d χ hχU hχV α.1 α.2,
    GeometricPhysicalCurvatureDifferenceLocal.rateClass_ae G c i hBU u v U V d χ hχU hχV β.1 β.2,
    GeometricPhysicalCurvatureDifferenceLocal.spaceTimeClass_ae G c i hBU u v U V d χ hχU hχV hpositiveU hpositiveV hr α.1 α.2,
    GeometricPhysicalCurvatureDifferenceLocal.spaceTimeClass_ae G c i hBU u v U V d χ hχU hχV hpositiveU hpositiveV hr β.1 β.2] with t hRα hRβ hQα hQβ
  exact congrArg₂ (fun x y : ℝ => x+y)
    (congrArg₂ (fun (L : StrongDual ℝ (GlobalSobolevGraph.Space rank)) (z : GlobalSobolevGraph.Space rank) => L z)
      hRα (congrArg (test G c i hBU u v U V d α β) hQβ))
    (congrArg₂ (fun (L : StrongDual ℝ (GlobalSobolevGraph.Space rank)) (z : GlobalSobolevGraph.Space rank) => L z)
      hRβ (congrArg (test G c i hBU u v U V d α β) hQα))

theorem component_rate_integrable (α β : Pair) :
    IntegrableOn (componentRate G c i hBU u v U V d hpositiveU hpositiveV hr α β) (Icc 0 T) :=
  (HilbertTripleOperatorEnergy.cross_rate_integrable (test G c i hBU u v U V d α β)
    (Q α.1 α.2) (Q β.1 β.2) (R α.1 α.2) (R β.1 β.2)).congr
      (component_rate_class_ae G c i hBU u v U V d hpositiveU hpositiveV hr α β)

theorem component_energy_class_primitive (α β : Pair) {t : ℝ} (ht : t∈Icc 0 T) :
    componentEnergy G c i hBU u v U V d α β t-componentEnergy G c i hBU u v U V d α β 0=
      ∫ a in 0..t,R α.1 α.2 a (test G c i hBU u v U V d α β (Q β.1 β.2 a))+
        R β.1 β.2 a (test G c i hBU u v U V d α β (Q α.1 α.2 a)) := by
  exact HilbertTripleOperatorEnergy.cross_primitive (GlobalSobolevGraph.value (rank := rank))
    (multiplier G c i hBU u v U V d α β) (test G c i hBU u v U V d α β)
    (ScalarSobolevDuality.value_lift (weight G c i hBU u v U V d α β))
    (ScalarSobolevDuality.value_symmetric (weight G c i hBU u v U V d α β))
    (C α.1 α.2) (C β.1 β.2)
    (GeometricPhysicalCurvatureDifferenceLocal.continuous_curvature G c i hBU u v U V χ α.1 α.2).continuousOn
    (GeometricPhysicalCurvatureDifferenceLocal.continuous_curvature G c i hBU u v U V χ β.1 β.2).continuousOn
    (Q α.1 α.2) (Q β.1 β.2) (R α.1 α.2) (R β.1 β.2)
    (GeometricPhysicalCurvatureDifferenceLocal.value_spaceTimeClass_ae G c i hBU u v U V d χ hχU hχV hpositiveU hpositiveV hr α.1 α.2)
    (GeometricPhysicalCurvatureDifferenceLocal.value_spaceTimeClass_ae G c i hBU u v U V d χ hχU hχV hpositiveU hpositiveV hr β.1 β.2)
    (fun _ ht => GeometricPhysicalCurvatureDifferenceLocal.primitive_rateClass G c i hBU u v U V d χ hχU hχV hr α.1 α.2 ht)
    (fun _ ht => GeometricPhysicalCurvatureDifferenceLocal.primitive_rateClass G c i hBU u v U V d χ hχU hχV hr β.1 β.2 ht) hT ht

theorem component_energy_primitive (α β : Pair) {t : ℝ} (ht : t∈Icc 0 T) :
    componentEnergy G c i hBU u v U V d α β t=
      ∫ a in Icc 0 t,componentRate G c i hBU u v U V d hpositiveU hpositiveV hr α β a :=
  scalar_energy_primitive ht (component_initial G c i hBU u v U V d hr α β)
    (component_energy_class_primitive G c i hBU u v U V d hpositiveU hpositiveV hr α β ht)
    (component_rate_class_ae G c i hBU u v U V d hpositiveU hpositiveV hr α β)

theorem rate_integrable : IntegrableOn (rate G c i hBU u v U V d hpositiveU hpositiveV hr) (Icc (0 : ℝ) T) :=
  (integrable_finsetSum Finset.univ (fun α _ => integrable_finsetSum Finset.univ
    (fun β _ => component_rate_integrable G c i hBU u v U V d hpositiveU hpositiveV hr α β))).const_mul (1/2 : ℝ)

theorem energy_zero_initial {t : ℝ} (ht : t∈Icc 0 T) : energy G c i hBU u v U V d t=
    ∫ a in Icc 0 t,rate G c i hBU u v U V d hpositiveU hpositiveV hr a := by
  have hs : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc le_rfl ht.2
  rw [energy_eq_sum]
  calc
    _ = (1/2 : ℝ)*∑ α : Pair,∑ β : Pair,∫ a in Icc 0 t,componentRate G c i hBU u v U V d hpositiveU hpositiveV hr α β a := by
      congr 1
      apply Finset.sum_congr rfl
      intro α _
      exact Finset.sum_congr rfl (fun β _ => component_energy_primitive G c i hBU u v U V d hpositiveU hpositiveV hr α β ht)
    _ = _ := by
      change _=∫ a in Icc 0 t,(1/2 : ℝ)*∑ α : Pair,∑ β : Pair,
        componentRate G c i hBU u v U V d hpositiveU hpositiveV hr α β a
      rw [integral_const_mul,integral_finsetSum _ (fun α _ => integrable_finsetSum _
        (fun β _ => (component_rate_integrable G c i hBU u v U V d hpositiveU hpositiveV hr α β).mono_set hs))]
      congr 1
      apply Finset.sum_congr rfl
      intro α _
      exact (integral_finsetSum _ (fun β _ =>
        (component_rate_integrable G c i hBU u v U V d hpositiveU hpositiveV hr α β).mono_set hs)).symm

theorem energy_between {s₀ t : ℝ} (hs₀ : s₀∈Icc 0 T) (ht : t∈Icc 0 T) :
    energy G c i hBU u v U V d t-energy G c i hBU u v U V d s₀=
      ∫ a in s₀..t,rate G c i hBU u v U V d hpositiveU hpositiveV hr a := by
  have hi := rate_integrable G c i hBU u v U V d hpositiveU hpositiveV hr
  have h0s : IntervalIntegrable (rate G c i hBU u v U V d hpositiveU hpositiveV hr) volume 0 s₀ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs₀.1).mpr (hi.mono_set (Icc_subset_Icc le_rfl hs₀.2))
  have h0t : IntervalIntegrable (rate G c i hBU u v U V d hpositiveU hpositiveV hr) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hi.mono_set (Icc_subset_Icc le_rfl ht.2))
  have hp (τ : ℝ) (hτ : τ∈Icc 0 T) : energy G c i hBU u v U V d τ=
      ∫ a in 0..τ,rate G c i hBU u v U V d hpositiveU hpositiveV hr a := by
    rw [intervalIntegral.integral_of_le hτ.1,←integral_Icc_eq_integral_Ioc]
    exact energy_zero_initial G c i hBU u v U V d hpositiveU hpositiveV hr hτ
  rw [←intervalIntegral.integral_interval_sub_left h0t h0s,←hp t ht,←hp s₀ hs₀]

include hpositiveU hpositiveV hr in
theorem energy_absolutelyContinuous : PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval
    (energy G c i hBU u v U V d) 0 T := by
  apply IntegrableScalarPrimitive.absolutelyContinuous (A₀ := energy G c i hBU u v U V d 0) (rate_integrable G c i hBU u v U V d hpositiveU hpositiveV hr)
  intro t ht
  rw [energy_initial G c i hBU u v U V d hr,sub_zero,intervalIntegral.integral_of_le ht.1,←integral_Icc_eq_integral_Ioc]
  exact energy_zero_initial G c i hBU u v U V d hpositiveU hpositiveV hr ht

theorem energy_eq_intrinsic (t : ℝ) : energy G c i hBU u v U V d t=
    (1/2 : ℝ)*(s).tensorEnergy (native G c i hBU u v U V d t) :=
  MetricTensorCutoffEnergy.diagonal_eq_energy s _

theorem energy_bounds (t : ℝ) :
    ((1/2 : ℝ)*((s).densityLower/(s).traceBound^2))*‖native G c i hBU u v U V d t‖^2≤energy G c i hBU u v U V d t ∧
      energy G c i hBU u v U V d t≤((1/2 : ℝ)*((s).densityUpper*(s).inverseTraceBound^2))*‖native G c i hBU u v U V d t‖^2 :=
  MetricTensorCutoffEnergy.diagonal_bounds s _

theorem energy_nonneg (t : ℝ) : 0≤energy G c i hBU u v U V d t :=
  MetricTensorCutoffEnergy.diagonal_nonneg s _

theorem energy_zero_iff (t : ℝ) : energy G c i hBU u v U V d t=0 ↔ native G c i hBU u v U V d t=0 := by
  constructor
  · intro he
    have hl := (energy_bounds G c i hBU u v U V d t).1
    have hc := MetricTensorCutoffEnergy.lower_coefficient_pos s
    rw [he] at hl
    have hsq : ‖native G c i hBU u v U V d t‖^2≤0 :=
      (mul_le_mul_iff_right₀ hc).mp (by simpa only [mul_zero] using hl)
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (native G c i hBU u v U V d t)]
  · intro hF
    change MetricPatchWeakPairing.twoPair s _ _=0
    rw [hF]
    simp only [MetricPatchWeakPairing.twoPair,inner_zero_left,mul_zero]

end
end YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureMetricEnergy
