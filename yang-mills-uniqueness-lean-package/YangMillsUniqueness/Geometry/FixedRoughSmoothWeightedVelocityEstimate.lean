import YangMillsUniqueness.Geometry.FixedRoughSmoothCutoffEnergyIdentity
import YangMillsUniqueness.Geometry.MetricCutoffAnnularForcingTime
import YangMillsUniqueness.Analysis.TimeWeightedIntegrableSource
import YangMillsUniqueness.Geometry.JointSmoothMetricCutoffVelocityDissipation
import YangMillsUniqueness.Geometry.FixedRoughSmoothCutoffAbsorption

/-! Actual time-weighted localized source velocity and its weighted trace.
The concrete native-curvature threshold supplies reaction absorption; the
original weak-flow velocity supplies the genuine integrable time inputs. -/
namespace YangMillsUniqueness.Geometry.WeightedCutoffVelocityInputs
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric Filter Gauge
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {T : ℝ} {V : Set Domain} (hV : IsOpen V)
  (B : ℝ → MatrixConnection rank)
  (hB : ∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain => B z.1 z.2 j) (Ioo 0 T×ˢV))
  {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p) (hKV : s.K⊆V)
  (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
local notation "Eφ" => JointSmoothMetricCutoffVelocityEnergy.energy hV B hB s hKV φ hφ.continuous.continuousOn

theorem energy_continuousOn : ContinuousOn Eφ (Ioo 0 T) := by
  intro t ht
  exact (JointSmoothMetricCutoffVelocityEnergy.energy_hasDerivAt hV B hB s hKV φ hφ.continuous.continuousOn ht).continuousAt.continuousWithinAt

theorem energy_continuousOn_ioc {τ : ℝ} (hτ : τ<T) : ContinuousOn Eφ (Ioc 0 τ) :=
  (energy_continuousOn hV B hB s hKV φ hφ).mono (fun _ ht => ⟨ht.1,ht.2.trans_lt hτ⟩)

theorem energy_hasDerivAt_deriv {t : ℝ} (ht : t∈Ioo 0 T) : HasDerivAt Eφ (deriv Eφ t) t :=
  (JointSmoothMetricCutoffVelocityEnergy.energy_hasDerivAt hV B hB s hKV φ hφ.continuous.continuousOn ht).differentiableAt.hasDerivAt

end
end YangMillsUniqueness.Geometry.WeightedCutoffVelocityInputs

namespace YangMillsUniqueness.Geometry.FixedRoughSmoothWeightedVelocityEstimate
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open JointSmoothCurvatureTimeVariation JointSmoothMetricCodifferentialTime
open MetricOneFormWeitzenbock MetricOneFormCompactGreen
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c)
  (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U,S x∈G.carrier)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {V : Set Domain} (hV : IsOpen V) (hKV : (CompactBundleCover.patches i).K⊆V)
  (B : ℝ → MatrixConnection rank)
  (hB : ∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain => B z.1 z.2 j) (Ioo 0 T×ˢV))
  (hImage : ∀ t∈Ioo 0 T,MetricRoughGaugeLocalEquation.localConnection G c i S D hG
    (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)) =ᵐ[
      domainMeasure (CompactBundleCover.patches i).U] SmoothConnectionGauge.valueField (B t))
  (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
local notation "s" => CompactBundleCover.patches i
local notation "Eφ" => JointSmoothMetricCutoffVelocityEnergy.energy hV B hB s hKV φ hφ.continuous.continuousOn

include hImage in
theorem energy_integrableOn_prefix (hT : 0<T) {τ : ℝ} (hτ : τ≤T) : IntegrableOn Eφ (Icc 0 τ) volume := by
  have hq : MemLp (JointSmoothMetricVelocityEnergy.velocityPath hV B hB (CompactBundleCover.patches i) hKV)
      2 (volume.restrict (Icc 0 T)) :=
    FixedRoughSmoothTimeVelocity.extendedSmoothVelocity_memLp G c i S D hG u hV hKV B hB hImage hT
  have hi : IntegrableOn Eφ (Icc 0 T) volume :=
    JointSmoothMetricCutoffVelocityEnergy.energy_integrable hV B hB (CompactBundleCover.patches i) hKV
      φ hφ.continuous.continuousOn hq
  exact hi.mono_set (Icc_subset_Icc_right hτ)

include hV hB hKV hImage hφ in
theorem forcing_integrableOn_prefix (hφU : tsupport φ⊆(CompactBundleCover.patches i).U)
    (hT : 0<T) {τ : ℝ} (hτ : τ≤T) :
    IntegrableOn (FixedRoughSmoothAnnularForcingTime.forcing φ B) (Icc 0 τ) volume := by
  have hi : IntegrableOn (FixedRoughSmoothAnnularForcingTime.forcing φ B) (Icc 0 T) volume :=
    FixedRoughSmoothAnnularForcingTime.forcing_integrable G c i S D hG u hV hKV B hB hImage φ hφ hφU hT
  exact hi.mono_set (Icc_subset_Icc_right hτ)

variable (hw : WeakGradient (CompactBundleCover.patches i).U S D)
  (hLie : ∀ t∈Ioo 0 T,∀ x∈V,∀ j,B t x j∈G.lie)
  (hφs : HasCompactSupport φ) {W : Set Domain} (hW : IsOpen W)
  (hWU : W⊆(CompactBundleCover.patches i).U) (hφW : tsupport φ⊆W)
local notation "p" => CompactBundleCover.centers i
local notation "Dφ" => JointSmoothMetricCutoffVelocityDissipation.dissipation p B φ
local notation "Fφ" => FixedRoughSmoothAnnularForcingTime.forcing φ B
local notation "Fw" => fun t => MetricPatchSubdomain.mapLp s hW hWU 2
  (MetricRoughGaugeLocalEquation.localCurvature G c i S hG
    (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t)))
open CutoffVelocityAbsorptionConstants

include hV hB hKV hw hLie hImage hφs hW hWU hφW in
/-- Actual weighted source-velocity dissipation from the original weak flow.
Only literal native-curvature smallness is required; no differential-inequality
contract or initial gradient/velocity trace is added. -/
theorem weighted_dissipation {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T)
    (hsmall : ∀ t∈Ioo 0 τ,‖Fw t‖≤curvatureThreshold (rank := rank) p s) :
    IntegrableOn (fun t => t*Dφ t) (Icc 0 τ) volume∧
      τ*Eφ τ+(∫ t in Icc 0 τ,t*Dφ t)≤
        (1+energyConstant (rank := rank) p s*τ)*(∫ t in Icc 0 τ,Eφ t)+
          τ*forcingConstant p s*(∫ t in Icc 0 τ,Fφ t) := by
  let C : ℝ := energyConstant (rank := rank) p s
  let K : ℝ := forcingConstant p s
  have hT : 0<T := hτ0.trans hτT
  have hφU : tsupport φ⊆(s).U := hφW.trans hWU
  have hEi := energy_integrableOn_prefix G c i S D hG u hV hKV B hB hImage φ hφ hT hτT.le
  have hFi := forcing_integrableOn_prefix G c i S D hG u hV hKV B hB hImage φ hφ hφU hT hτT.le
  have hEY : ∀ t∈Icc 0 τ,0≤Eφ t := fun t _ =>
    JointSmoothMetricCutoffVelocityEnergy.energy_nonneg hV B hB s hKV φ hφ.continuous.continuousOn t
  have hDZ : ∀ t∈Icc 0 τ,0≤Dφ t := fun t _ =>
    JointSmoothMetricCutoffVelocityDissipation.dissipation_nonneg p B s φ hφU t
  have hYd : ∀ t∈Ioo 0 τ,HasDerivAt Eφ (deriv Eφ t) t := fun t ht =>
    WeightedCutoffVelocityInputs.energy_hasDerivAt_deriv hV B hB s hKV φ hφ ⟨ht.1,ht.2.trans hτT⟩
  have hineq : ∀ t∈Ioo 0 τ,deriv Eφ t+Dφ t≤C*Eφ t+K*Fφ t := by
    intro t ht
    exact FixedRoughSmoothCutoffAbsorption.deriv_add_dissipation_le G c i S D hG u hV hKV B hB
      hw hLie hImage φ hφ hφs hW hWU hφW hT ⟨ht.1,ht.2.trans hτT⟩ (hsmall t ht)
  have hz := TimeWeightedIntegrableSource.dissipation_integrable_and_bound
    (Y := Eφ) (Y' := fun t => deriv Eφ t) (Z := Dφ) (D := fun t => K*Fφ t) (C := C) hτ0
    (energyConstant_nonneg (rank := rank) p s)
    (fun t _ => mul_nonneg (forcingConstant_nonneg p s) (FixedRoughSmoothAnnularForcingTime.forcing_nonneg φ B t))
    hEY hDZ (WeightedCutoffVelocityInputs.energy_continuousOn_ioc hV B hB s hKV φ hφ hτT)
    (JointSmoothMetricCutoffVelocityDissipation.dissipation_continuousOn_ioc p hV B hB s hKV φ
      hφ.continuous.continuousOn hφU hτT) hYd hineq hEi (hFi.const_mul K)
  refine ⟨hz.1,?_⟩
  have hb := hz.2
  rw [integral_const_mul] at hb
  simpa only [C,K,mul_assoc] using hb

include hV hB hKV hw hLie hImage hφs hW hWU hφW in
theorem weighted_prefix {τ t : ℝ} (hτT : τ<T)
    (hsmall : ∀ u∈Ioo 0 τ,‖Fw u‖≤curvatureThreshold (rank := rank) p s) (ht : t∈Ioc 0 τ) :
    t*Eφ t+(∫ u in Icc 0 t,u*Dφ u)≤
      (1+energyConstant (rank := rank) p s*t)*(∫ u in Icc 0 t,Eφ u)+
        t*forcingConstant p s*(∫ u in Icc 0 t,Fφ u) :=
  (weighted_dissipation G c i S D hG u hV hKV B hB hImage φ hφ hw hLie hφs hW hWU hφW
    ht.1 (ht.2.trans_lt hτT) (fun v hv => hsmall v ⟨hv.1,hv.2.trans_le ht.2⟩)).2

include hV hB hKV hw hLie hImage hφs hW hWU hφW in
/-- The weighted trace tends to zero as a consequence of actual L1 inputs
and the derived PDE estimate, without an initial source-velocity H1 trace. -/
theorem weighted_trace_zero {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T)
    (hsmall : ∀ t∈Ioo 0 τ,‖Fw t‖≤curvatureThreshold (rank := rank) p s) :
    Tendsto (fun t => t*Eφ t+∫ u in Icc 0 t,u*Dφ u) (𝓝[Icc 0 τ] 0) (𝓝 0) := by
  let C : ℝ := energyConstant (rank := rank) p s
  let K : ℝ := forcingConstant p s
  have hT : 0<T := hτ0.trans hτT
  have hφU : tsupport φ⊆(s).U := hφW.trans hWU
  have hEi := energy_integrableOn_prefix G c i S D hG u hV hKV B hB hImage φ hφ hT hτT.le
  have hFi := forcing_integrableOn_prefix G c i S D hG u hV hKV B hB hImage φ hφ hφU hT hτT.le
  have hpreE : ContinuousWithinAt (fun t => ∫ u in Icc 0 t,Eφ u) (Icc 0 τ) 0 :=
    (intervalIntegral.continuousOn_primitive_Icc hEi) 0 ⟨le_rfl,hτ0.le⟩
  have hpreF : ContinuousWithinAt (fun t => ∫ u in Icc 0 t,Fφ u) (Icc 0 τ) 0 :=
    (intervalIntegral.continuousOn_primitive_Icc hFi) 0 ⟨le_rfl,hτ0.le⟩
  have hright : ContinuousWithinAt
      (fun t => (1+C*t)*(∫ u in Icc 0 t,Eφ u)+t*K*(∫ u in Icc 0 t,Fφ u)) (Icc 0 τ) 0 :=
    ((continuousWithinAt_const.add (continuousWithinAt_const.mul continuousWithinAt_id)).mul hpreE).add
      ((continuousWithinAt_id.mul continuousWithinAt_const).mul hpreF)
  have hlim : Tendsto (fun t => (1+C*t)*(∫ u in Icc 0 t,Eφ u)+t*K*(∫ u in Icc 0 t,Fφ u))
      (𝓝[Icc 0 τ] 0) (𝓝 0) := by simpa [ContinuousWithinAt] using hright
  apply squeeze_zero' _ _ hlim
  · filter_upwards [self_mem_nhdsWithin] with t ht
    apply add_nonneg
    · exact mul_nonneg ht.1 (JointSmoothMetricCutoffVelocityEnergy.energy_nonneg hV B hB s hKV φ hφ.continuous.continuousOn t)
    · apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      exact mul_nonneg hv.1 (JointSmoothMetricCutoffVelocityDissipation.dissipation_nonneg p B s φ hφU v)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rcases eq_or_lt_of_le ht.1 with hz | hp
    · simp [←hz]
    · exact weighted_prefix G c i S D hG u hV hKV B hB hImage φ hφ hw hLie hφs hW hWU hφW hτT hsmall ⟨hp,ht.2⟩

include hV hB hKV hw hLie hImage hφs hW hWU hφW in
theorem weighted_energy_trace_zero {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T)
    (hsmall : ∀ t∈Ioo 0 τ,‖Fw t‖≤curvatureThreshold (rank := rank) p s) :
    Tendsto (fun t => t*Eφ t) (𝓝[Icc 0 τ] 0) (𝓝 0) := by
  have hφU : tsupport φ⊆(s).U := hφW.trans hWU
  have hlim := weighted_trace_zero G c i S D hG u hV hKV B hB hImage φ hφ hw hLie hφs hW hWU hφW hτ0 hτT hsmall
  apply squeeze_zero' _ _ hlim
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg ht.1 (JointSmoothMetricCutoffVelocityEnergy.energy_nonneg hV B hB s hKV φ hφ.continuous.continuousOn t)
  · exact Eventually.of_forall (fun t => by
      have hi : 0≤∫ v in Icc 0 t,v*Dφ v := by
        apply integral_nonneg_of_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
        exact mul_nonneg hv.1 (JointSmoothMetricCutoffVelocityDissipation.dissipation_nonneg p B s φ hφU v)
      exact le_add_of_nonneg_right hi)

end
end YangMillsUniqueness.Geometry.FixedRoughSmoothWeightedVelocityEstimate
