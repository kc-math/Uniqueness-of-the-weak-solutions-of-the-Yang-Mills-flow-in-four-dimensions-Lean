import YangMillsUniqueness.Geometry.MetricConnectionRemainderOperator
import YangMillsUniqueness.Geometry.MetricForcingRemainderYoung
import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureForcingDissipation
import YangMillsUniqueness.Geometry.GeometricMetricGeneratorEstimate
import YangMillsUniqueness.Analysis.ConstructedCurvatureNativeRepresentatives

/-! The SAME connection forcing remainder has a genuine localized L2
field constructed from the actual continuous connection difference and
larger-cutoff second curvature. Its time class and Young/prefix bound
use no unlocalized L2-time critical-curvature estimate. -/
namespace YangMillsUniqueness.Geometry.GeometricMetricConnectionRemainder
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open NativeCurvatureDualPairing
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
private theorem transfer_ae {E : Type*} {μ ν : Measure ℝ} {f g : ℝ → E}
    (hμ : μ=ν) (he : f =ᵐ[μ] g) : f =ᵐ[ν] g := by cases hμ;exact he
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
local notation "η" => GeometricNestedCurvatureCutoff.outer G c i hBU u v U V d
local notation "hηV" => GeometricNestedCurvatureCutoff.support_right G c i hBU u v U V d
local notation "parent" => CompactBundleCover.patches i
local notation "s" => GeometricBallSmoothEquation.patch G c i hBU
local notation "bδ" => ConstructedGeneratorDifferenceFields.connectionDifference U V
local notation "K" => GeometricCurvatureGeneratorResidual.curvatureFour G c i hBU u v U V d hpositiveV hr
local notation "coef" => GeometricMetricGeneratorEstimate.coefficient G c i hBU u v U V d hpositiveV hr
local notation "X" => GeometricPhysicalCurvatureForcingDissipation.localForcing G c i hBU u v U V d
local notation "D" => GeometricPhysicalCurvatureForcingDissipation.dissipation G c i hBU u v U V d
local notation "err" => GeometricPhysicalCurvatureForcingDissipation.connectionError G c i hBU u v U V d hpositiveV hr
local notation "c₁" => (IntrinsicMetricPatch.Patch.densityLower (GeometricBallSmoothEquation.patch G c i hBU)/
  IntrinsicMetricPatch.Patch.traceBound (GeometricBallSmoothEquation.patch G c i hBU))
local notation "ν" => volume.restrict (Icc (0 : ℝ) T)

def field (t : ℝ) : NativeOne rank b r :=
  MetricConnectionRemainderOperator.field parent hBU χ (bδ t) (fun i k => K i k t)

def remainder (t : ℝ) : ℝ := inner ℝ (X t) (field G c i hBU u v U V d hpositiveV hr t)

theorem continuous_connection_difference : Continuous bδ :=
  (ConstructedNativeCurvatureDualTime.continuous_connection U).sub
    (ConstructedNativeCurvatureDualTime.continuous_connection V)

theorem field_memLp : MemLp (field G c i hBU u v U V d hpositiveV hr) 2 ν :=
  MetricConnectionRemainderOperator.field_memLp parent hBU χ bδ
    (continuous_connection_difference G c i hBU u v U V).continuousOn
    (fun t j k => K j k t) (fun j k =>
      GeometricPhysicalCurvatureCriticalLocal.path_memLp G c i hBU v V d η hηV hpositiveV hr j k)

theorem remainder_integrable : IntegrableOn (remainder G c i hBU u v U V d hpositiveV hr) (Icc 0 T) :=
  CompactTimeBilinear.inner_integrable _ _
    (GeometricPhysicalCurvatureForcingDissipation.localForcing_memLp G c i hBU u v U V d)
    (field_memLp G c i hBU u v U V d hpositiveV hr)

theorem field_eq_cutoff_error {t : ℝ} (ht : t∈Ioc 0 T) : field G c i hBU u v U V d hpositiveV hr t=
    SmoothBallMultiplier.multiply b r χ (χ).continuous
      (GeometricPhysicalCurvatureForcingDissipation.connectionErrorField G c i hBU u v U V hpositiveV hr t) := by
  let Q := fun i k => ConstructedCurvatureGradientFields.critical V hpositiveV hr i k t
  have hKQ (j k : Fin 4) : (fun x => χ x • K j k t x) =ᵐ[domainMeasure (ball b r)] fun x => χ x • Q j k x := by
    filter_upwards [GeometricCurvatureGeneratorResidual.weighted_curvatureFour G c i hBU u v U V d hpositiveV hr ht j k,
      ConstructedCurvatureNativeRepresentatives.critical_ae_component V hpositiveV hr ht j k] with x hK hQ
    exact hK.trans (congrArg (fun v : MatrixFiber rank => χ x • v) hQ.symm)
  exact (MetricConnectionRemainderOperator.field_congr parent hBU χ (bδ t) (fun i k => K i k t) Q hKQ).trans
    (MetricConnectionRemainderOperator.field_eq_divergence parent hBU χ (bδ t) Q)

theorem connection_eq_remainder {t : ℝ} (ht : t∈Ioc 0 T) : err t=remainder G c i hBU u v U V d hpositiveV hr t := by
  have he := MetricCutoffForcingPair.weighted_inner_eq parent hBU χ (χ).continuous
    (GeometricPhysicalCurvatureForcingDissipation.forcingDifference G c i hBU u v U V t)
    (GeometricPhysicalCurvatureForcingDissipation.connectionErrorField G c i hBU u v U V hpositiveV hr t)
  change err t=inner ℝ (X t) (SmoothBallMultiplier.multiply b r χ (χ).continuous
    (GeometricPhysicalCurvatureForcingDissipation.connectionErrorField G c i hBU u v U V hpositiveV hr t)) at he
  rw [←field_eq_cutoff_error G c i hBU u v U V d hpositiveV hr ht] at he
  exact he

theorem connection_remainder_ae : err =ᵐ[ν] remainder G c i hBU u v U V d hpositiveV hr := by
  have he : err =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] remainder G c i hBU u v U V d hpositiveV hr := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact connection_eq_remainder G c i hBU u v U V d hpositiveV hr ⟨ht.1,ht.2.le⟩
  exact transfer_ae (Measure.restrict_congr_set Ioo_ae_eq_Icc) he

theorem connection_integrable : IntegrableOn err (Icc 0 T) :=
  (remainder_integrable G c i hBU u v U V d hpositiveV hr).congr
    (connection_remainder_ae G c i hBU u v U V d hpositiveV hr).symm

def constant : ℝ := MetricConnectionRemainderOperator.normConstant (rank := rank) parent hBU/c₁

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem constant_nonneg : 0≤constant G c i hBU :=
  div_nonneg (MetricConnectionRemainderOperator.normConstant_nonneg parent hBU)
    (div_pos (s).densityLower_pos (s).traceBound_pos).le

def connectionCoefficient (t : ℝ) : ℝ := ‖bδ t‖^2*coef t

theorem connectionCoefficient_integrable : IntegrableOn
    (connectionCoefficient G c i hBU u v U V d hpositiveV hr) (Icc 0 T) := by
  have he := (GeometricMetricGeneratorEstimate.coefficient_integrable G c i hBU u v U V d hpositiveV hr).mul_continuousOn
    ((continuous_connection_difference G c i hBU u v U V).norm.pow 2).continuousOn isCompact_Icc
  exact he.congr (Eventually.of_forall (fun _ => mul_comm _ _))

theorem remainder_young {ε : ℝ} (hε : 0<ε) (t : ℝ) :
    2*‖remainder G c i hBU u v U V d hpositiveV hr t‖≤ε*D t+
      (constant G c i hBU/ε)*connectionCoefficient G c i hBU u v U V d hpositiveV hr t := by
  have hb := MetricForcingRemainderYoung.pairing_young s hε (by norm_num : (0 : ℝ)≤2)
    (X t) (field G c i hBU u v U V d hpositiveV hr t)
  have hF := MetricConnectionRemainderOperator.norm_field_sq_le parent hBU χ (bδ t) (fun i k => K i k t)
  change ‖field G c i hBU u v U V d hpositiveV hr t‖^2≤
    MetricConnectionRemainderOperator.normConstant (rank := rank) parent hBU*‖bδ t‖^2*coef t at hF
  have hc : 0<c₁ := div_pos (s).densityLower_pos (s).traceBound_pos
  apply hb.trans
  apply (add_le_add_right (mul_le_mul_of_nonneg_left hF (by positivity)) _).trans_eq
  dsimp only [constant,connectionCoefficient]
  change ε*D t+_=ε*D t+_
  field_simp [ne_of_gt hε,ne_of_gt hc]
  ring

theorem connection_young {ε : ℝ} (hε : 0<ε) : ∀ᵐ t ∂ν,
    2*‖err t‖≤ε*D t+(constant G c i hBU/ε)*connectionCoefficient G c i hBU u v U V d hpositiveV hr t := by
  filter_upwards [connection_remainder_ae G c i hBU u v U V d hpositiveV hr] with t he
  rw [he]
  exact remainder_young G c i hBU u v U V d hpositiveV hr hε t

theorem integrated_connection_young {ε : ℝ} (hε : 0<ε) {t : ℝ} (ht : t∈Icc 0 T) :
    2*(∫ τ in Icc 0 t,‖err τ‖)≤ε*(∫ τ in Icc 0 t,D τ)+
      (constant G c i hBU/ε)*∫ τ in Icc 0 t,connectionCoefficient G c i hBU u v U V d hpositiveV hr τ := by
  have hs : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hE := ((connection_integrable G c i hBU u v U V d hpositiveV hr).mono_set hs).norm
  have hD := (GeometricPhysicalCurvatureForcingDissipation.dissipation_integrable G c i hBU u v U V d).mono_set hs
  have hK := (connectionCoefficient_integrable G c i hBU u v U V d hpositiveV hr).mono_set hs
  have he := integral_mono_ae (hE.const_mul 2) ((hD.const_mul ε).add (hK.const_mul (constant G c i hBU/ε)))
    (ae_restrict_of_ae_restrict_of_subset hs (connection_young G c i hBU u v U V d hpositiveV hr hε))
  simpa only [Pi.add_apply,integral_add (hD.const_mul ε) (hK.const_mul (constant G c i hBU/ε)),integral_const_mul] using he

end
end YangMillsUniqueness.Geometry.GeometricMetricConnectionRemainder
