import YangMillsUniqueness.Geometry.UniformParentCurvatureReactionThreshold
import YangMillsUniqueness.Geometry.UniformParentJointSourceRealization
import YangMillsUniqueness.Geometry.GeometricAuxiliaryFirstEnergyIntegrable
import YangMillsUniqueness.Geometry.UniformParentGlobalCurvatureEstimate

/-! Genuine weighted global second-curvature integrability on the canonical
reaction-threshold family, using the actual constructed global estimate.
Proper joint sources remain explicit; no pointwise estimate is a premise. -/
namespace YangMillsUniqueness.Geometry.UniformParentWeightedCurvatureEstimate
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
  (hJoint : UniformParentJointSourceRealization.Joint G c u v orbitU orbitV)
local notation "δ" => UniformParentCurvatureReactionThreshold.delta G c
local notation "hδ" => UniformParentCurvatureReactionThreshold.delta_pos G c
local notation "Y" => GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy G c δ hδ u v hT orbitU orbitV
local notation "Z" => GeometricAuxiliaryIntrinsicScalarTime.globalSecondEnergy G c δ hδ u v hT orbitU orbitV
local notation "D" => UniformParentWeightedVelocityDissipation.dissipation G c δ hδ u v orbitU orbitV

include hJoint in
theorem weighted_velocity_sum_integrable
    (C : UniformParentCurvatureReactionThreshold.Family G c u v → ℝ)
    (k : Bool) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t => t*∑ a : UniformParentCurvatureReactionThreshold.Family G c u v,C a*D k a t)
      (Icc 0 τ) volume := by
  have hi : IntegrableOn (fun t => ∑ a : UniformParentCurvatureReactionThreshold.Family G c u v,C a*(t*D k a t))
      (Icc 0 τ) volume :=
    integrable_finsetSum Finset.univ (fun a _ =>
      ((UniformParentWeightedVelocityDissipation.weighted_dissipation G c δ hδ u v orbitU orbitV
        (fun i j => hJoint false i j) (fun i j => hJoint true i j)
        (UniformParentCurvatureReactionThreshold.delta_le_velocity G c) k a hτ0 hτT).1.const_mul (C a)))
  exact hi.congr (Eventually.of_forall (fun t => by
    dsimp only
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => by ring)))

theorem weighted_first_integrable (k : Bool) {τ : ℝ} (hτT : τ≤T) :
    IntegrableOn (fun t => t*Y k t) (Icc 0 τ) volume :=
  (GeometricAuxiliaryFirstEnergyIntegrable.weighted_globalFirstEnergy_integrable
    G c u v hT orbitU orbitV δ hδ k).mono_set (Icc_subset_Icc_right hτT)

theorem second_stronglyMeasurable (k : Bool) : StronglyMeasurable (Z k) :=
  GeometricAuxiliaryIntrinsicScalarTime.globalSecondEnergy_stronglyMeasurable G c δ hδ u v hT orbitU orbitV k

theorem second_nonneg (k : Bool) (t : ℝ) : 0≤Z k t :=
  (GeometricAuxiliaryIntrinsicScalarTime.globalEnergy_nonneg G c δ hδ u v hT orbitU orbitV k t).2

theorem weighted_second_stronglyMeasurable (k : Bool) : StronglyMeasurable (fun t => t*Z k t) :=
  continuous_id.stronglyMeasurable.mul (second_stronglyMeasurable G c u v hT orbitU orbitV k)

theorem ae_mem_positive_prefix (τ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) τ),t∈Ioo 0 τ := by
  have h := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) τ))
  rwa [Measure.restrict_congr_set (μ := volume) Ioo_ae_eq_Icc] at h

include hJoint in
theorem weighted_majorant_integrable
    (C : UniformParentCurvatureReactionThreshold.Family G c u v → ℝ) (L R : ℝ)
    (k : Bool) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t => (4/3 : ℝ)*(t*(∑ a : UniformParentCurvatureReactionThreshold.Family G c u v,C a*D k a t)+
      L*(t*Y k t)+t*R)) (Icc 0 τ) volume := by
  have hR : IntegrableOn (fun t : ℝ => t*R) (Icc 0 τ) volume :=
    (continuous_id.mul continuous_const).integrableOn_Icc
  exact (((weighted_velocity_sum_integrable G c u v orbitU orbitV hJoint C k hτ0 hτT).add
    ((weighted_first_integrable G c u v hT orbitU orbitV k hτT.le).const_mul L)).add hR).const_mul (4/3 : ℝ)


local notation "Vsum" => UniformParentGlobalCurvatureEstimate.velocitySum G c u v orbitU orbitV
local notation "Clower" => UniformParentGlobalCurvatureEstimate.lowerConstant G c u v
local notation "Rtotal" => UniformParentGlobalCurvatureEstimate.remainder G c u v

include hJoint in
theorem actual_weighted_velocity_integrable (k : Bool) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t => t*Vsum k t) (Icc 0 τ) volume := by
  simpa only [UniformParentGlobalCurvatureEstimate.velocitySum] using
    weighted_velocity_sum_integrable G c u v orbitU orbitV hJoint
      (fun a => MetricCurvatureSecondEstimate.velocityConstant
        (CompactBundleCover.centers a.1) (CompactBundleCover.patches a.1)) k hτ0 hτT

include hJoint in
theorem actual_weighted_majorant_integrable (k : Bool) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t => (4/3 : ℝ)*(t*Vsum k t+Clower*(t*Y k t)+t*Rtotal))
      (Icc 0 τ) volume := by
  simpa only [UniformParentGlobalCurvatureEstimate.velocitySum] using
    weighted_majorant_integrable G c u v hT orbitU orbitV hJoint
      (fun a => MetricCurvatureSecondEstimate.velocityConstant
        (CompactBundleCover.centers a.1) (CompactBundleCover.patches a.1))
      Clower Rtotal k hτ0 hτT

include hJoint in
theorem weighted_second_le_ae (k : Bool) {τ : ℝ} (hτT : τ<T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 τ),t*Z k t≤
      (4/3 : ℝ)*(t*Vsum k t+Clower*(t*Y k t)+t*Rtotal) := by
  filter_upwards [ae_mem_positive_prefix τ] with t ht
  have h := UniformParentGlobalCurvatureEstimate.global_second_le
    G c u v hT orbitU orbitV hJoint k t ⟨ht.1,ht.2.trans hτT⟩
  change Z k t≤(4/3 : ℝ)*(Vsum k t+Clower*Y k t+Rtotal) at h
  have hh := mul_le_mul_of_nonneg_left h ht.1.le
  convert hh using 1
  ring

include hJoint in
theorem weighted_second_integrable (k : Bool) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t => t*Z k t) (Icc 0 τ) volume := by
  apply (actual_weighted_majorant_integrable G c u v hT orbitU orbitV hJoint k hτ0 hτT).mono'
    (weighted_second_stronglyMeasurable G c u v hT orbitU orbitV k).aestronglyMeasurable
  filter_upwards [weighted_second_le_ae G c u v hT orbitU orbitV hJoint k hτT,
    ae_mem_positive_prefix τ] with t hb ht
  change ‖t*Z k t‖≤_
  rwa [Real.norm_of_nonneg (mul_nonneg ht.1.le (second_nonneg G c u v hT orbitU orbitV k t))]

include hJoint in
theorem weighted_second_prefix_le (k : Bool) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    (∫ t in Icc 0 τ,t*Z k t)≤
      ∫ t in Icc 0 τ,(4/3 : ℝ)*(t*Vsum k t+Clower*(t*Y k t)+t*Rtotal) :=
  integral_mono_ae (weighted_second_integrable G c u v hT orbitU orbitV hJoint k hτ0 hτT)
    (actual_weighted_majorant_integrable G c u v hT orbitU orbitV hJoint k hτ0 hτT)
    (weighted_second_le_ae G c u v hT orbitU orbitV hJoint k hτT)

end
end YangMillsUniqueness.Geometry.UniformParentWeightedCurvatureEstimate
