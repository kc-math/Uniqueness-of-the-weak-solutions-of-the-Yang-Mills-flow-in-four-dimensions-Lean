import YangMillsUniqueness.Geometry.GeometricAuxiliaryCriticalCoefficient
import YangMillsUniqueness.Geometry.UniformParentWeightedCurvatureEstimate

/-! Genuine weighted time L1 for the EXISTING auxiliary intrinsic critical
coefficient at the actual reaction threshold. It is not identified with
the distinct common-chart/adaptive comparison coefficient. -/
namespace YangMillsUniqueness.Geometry.UniformParentWeightedCriticalCoefficient
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
local notation "δ" => UniformParentCurvatureReactionThreshold.delta G c
local notation "hδ" => UniformParentCurvatureReactionThreshold.delta_pos G c
local notation "K" => GeometricAuxiliaryCriticalCoefficient.auxiliaryCriticalCoefficient G c δ hδ u v hT orbitU orbitV
local notation "Y" => GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy G c δ hδ u v hT orbitU orbitV
local notation "Z" => GeometricAuxiliaryIntrinsicScalarTime.globalSecondEnergy G c δ hδ u v hT orbitU orbitV
local notation "C" => GeometricAuxiliaryCriticalCoefficient.comparisonConstant G c
local notation "L" => GeometricAuxiliaryCriticalCoefficient.lowerOrderConstant G c δ hδ u v

theorem weighted_coefficient_stronglyMeasurable (k : Bool) : StronglyMeasurable (fun t => t*K k t) :=
  stronglyMeasurable_id.mul
    (GeometricAuxiliaryCriticalCoefficient.auxiliaryCriticalCoefficient_stronglyMeasurable G c δ hδ u v hT orbitU orbitV k)

theorem weighted_coefficient_le_ae (k : Bool) (τ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 τ),t*K k t≤C*(t*Z k t+L*(t*Y k t)) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have h := mul_le_mul_of_nonneg_left
    (GeometricAuxiliaryCriticalCoefficient.auxiliaryCriticalCoefficient_le G c δ hδ u v hT orbitU orbitV k t) ht.1
  convert h using 1
  ring

variable (hJoint : UniformParentJointSourceRealization.Joint G c u v orbitU orbitV)

include hJoint in
theorem weighted_majorant_integrable (k : Bool) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t => C*(t*Z k t+L*(t*Y k t))) (Icc 0 τ) volume :=
  ((UniformParentWeightedCurvatureEstimate.weighted_second_integrable G c u v hT orbitU orbitV hJoint k hτ0 hτT).add
    ((UniformParentWeightedCurvatureEstimate.weighted_first_integrable G c u v hT orbitU orbitV k hτT.le).const_mul L)).const_mul C

include hJoint in
theorem weighted_coefficient_integrable (k : Bool) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t => t*K k t) (Icc 0 τ) volume := by
  apply (weighted_majorant_integrable G c u v hT orbitU orbitV hJoint k hτ0 hτT).mono'
    (weighted_coefficient_stronglyMeasurable G c u v hT orbitU orbitV k).aestronglyMeasurable
  filter_upwards [weighted_coefficient_le_ae G c u v hT orbitU orbitV k τ,
    ae_restrict_mem measurableSet_Icc] with t hb ht
  change ‖t*K k t‖≤_
  rwa [Real.norm_of_nonneg (mul_nonneg ht.1
    (GeometricAuxiliaryCriticalCoefficient.auxiliaryCriticalCoefficient_nonneg G c δ hδ u v hT orbitU orbitV k t))]

include hJoint in
theorem weighted_coefficient_prefix_le (k : Bool) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    (∫ t in Icc 0 τ,t*K k t)≤∫ t in Icc 0 τ,C*(t*Z k t+L*(t*Y k t)) :=
  integral_mono_ae (weighted_coefficient_integrable G c u v hT orbitU orbitV hJoint k hτ0 hτT)
    (weighted_majorant_integrable G c u v hT orbitU orbitV hJoint k hτ0 hτT)
    (weighted_coefficient_le_ae G c u v hT orbitU orbitV k τ)

include hJoint in
theorem weighted_pair_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t => t*(K false t+K true t)) (Icc 0 τ) volume := by
  have h := (weighted_coefficient_integrable G c u v hT orbitU orbitV hJoint false hτ0 hτT).add
    (weighted_coefficient_integrable G c u v hT orbitU orbitV hJoint true hτ0 hτT)
  exact h.congr (Eventually.of_forall (fun t => by simp only [Pi.add_apply];ring))

end
end YangMillsUniqueness.Geometry.UniformParentWeightedCriticalCoefficient
