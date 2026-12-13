import YangMillsUniqueness.Geometry.GeometricAuxiliaryFirstWeightedTrace
import YangMillsUniqueness.Geometry.GeometricAuxiliaryFirstEnergyIntegrable
import YangMillsUniqueness.Geometry.UniformParentJointSourceRealization

/-! Actual bounded tY and integrable tY² from the SAME global first
curvature energy. The finite actual source-energy envelope is continuous
at positive time and has its already proved weighted zero trace. -/
namespace YangMillsUniqueness.Geometry.GeometricWeightedFirstEnergySquare
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators Classical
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
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
  (hJoint : UniformParentJointSourceRealization.Joint G c u v orbitU orbitV)
local notation "flow" => GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v
local notation "orbit" => GeometricAuxiliaryIntrinsicScalarEnergy.orbit G c u v orbitU orbitV
local notation "Family" => GeometricAuxiliaryFirstTraceCover.Family G c u v hT orbitU orbitV
local notation "D" => GeometricAuxiliaryFirstTraceCover.datum G c u v hT orbitU orbitV
local notation "out" => GeometricAuxiliaryFirstTraceCover.output G c u v hT orbitU orbitV
local notation "hp" => GeometricAuxiliaryFirstTraceCover.positive_orbit G c u v hT orbitU orbitV
local notation "φ" => GeometricAuxiliaryFirstTraceCover.cutoff G c u v hT orbitU orbitV
local notation "E" => GeometricAuxiliaryFirstTraceCover.energy G c u v hT orbitU orbitV

include hJoint in
theorem local_energy_continuousOn (k : Bool) (a : Family) : ContinuousOn (E k a) (Ioo 0 T) := by
  let o := orbit k (D a).ball.index
  have hLie : ∀ t∈Ioo 0 T,∀ x∈o.smoothDomain,∀ j,o.image t x j∈G.lie :=
    fun t ht x hx j => o.lie t ⟨ht.1,ht.2.le⟩ x hx j
  have hImage : ∀ t∈Ioo 0 T,MetricRoughGaugeLocalEquation.localConnection G c (D a).ball.index
      o.gauge.value.val o.gauge.derivative o.gauge.value.property
      ((setting G c).coefficient ((flow k).connection t)) =ᵐ[domainMeasure (CompactBundleCover.patches (D a).ball.index).U]
        SmoothConnectionGauge.valueField (o.image t) :=
    fun t ht => o.equation t ⟨ht.1,ht.2.le⟩
  exact FixedRoughSmoothIntrinsicFirstEnergy.cutoffFirstEnergy_continuousOn G c (D a).ball.index (D a).ball.inside
    (flow k) o.gauge.value.val o.gauge.derivative o.gauge.weak_gradient o.gauge.value.property
    o.open_domain o.compact_within o.image (hJoint k (D a).ball.index) hLie hImage
    (out k a) (hp k a) (D a).ball.positive (φ a)

include hJoint in
theorem local_weighted_continuousOn (k : Bool) (a : Family) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    ContinuousOn (fun t => t*E k a t) (Icc 0 τ) := by
  intro t ht
  by_cases hz : t=0
  · subst t
    change Tendsto (fun t => t*E k a t) (𝓝[Icc 0 τ] 0) (𝓝 (0*E k a 0))
    simpa only [zero_mul] using GeometricAuxiliaryFirstWeightedTrace.local_weighted_trace_zero
      G c u v hT orbitU orbitV (fun i j => hJoint false i j) (fun i j => hJoint true i j) k a hτ0 hτT
  · have htpos : 0<t := lt_of_le_of_ne ht.1 (Ne.symm hz)
    have htI : t∈Ioo 0 T := ⟨htpos,ht.2.trans_lt hτT⟩
    exact ((continuousOn_id.mul (local_energy_continuousOn G c u v hT orbitU orbitV hJoint k a)) t htI).continuousAt
      (isOpen_Ioo.mem_nhds htI) |>.continuousWithinAt

def weightedEnvelope (k : Bool) (t : ℝ) : ℝ := ∑ a : Family,t*E k a t

include hJoint in
theorem weightedEnvelope_continuousOn (k : Bool) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    ContinuousOn (weightedEnvelope G c u v hT orbitU orbitV k) (Icc 0 τ) :=
  continuousOn_finsetSum Finset.univ (fun a _ => local_weighted_continuousOn G c u v hT orbitU orbitV hJoint k a hτ0 hτT)

def bound (k : Bool) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) : ℝ :=
  |Classical.choose (isCompact_Icc.exists_bound_of_continuousOn
    (weightedEnvelope_continuousOn G c u v hT orbitU orbitV hJoint k hτ0 hτT))|+1

theorem bound_pos (k : Bool) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    0<bound G c u v hT orbitU orbitV hJoint k hτ0 hτT := by
  unfold bound
  positivity

variable (δ : ℝ) (hδ : 0<δ)
local notation "Y" => GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy G c δ hδ u v hT orbitU orbitV

theorem weighted_first_le_bound (k : Bool) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) {t : ℝ} (ht : t∈Icc 0 τ) :
    t*Y k t≤bound G c u v hT orbitU orbitV hJoint k hτ0 hτT := by
  have hC := Classical.choose_spec (isCompact_Icc.exists_bound_of_continuousOn
    (weightedEnvelope_continuousOn G c u v hT orbitU orbitV hJoint k hτ0 hτT))
  calc
    _ ≤ t*∑ a : Family,E k a t := mul_le_mul_of_nonneg_left
      (GeometricAuxiliaryFirstTraceCover.globalFirstEnergy_le G c u v hT orbitU orbitV δ hδ k t) ht.1
    _ = weightedEnvelope G c u v hT orbitU orbitV k t := Finset.mul_sum _ _ _
    _ ≤ ‖weightedEnvelope G c u v hT orbitU orbitV k t‖ := le_abs_self _
    _ ≤ Classical.choose (isCompact_Icc.exists_bound_of_continuousOn
        (weightedEnvelope_continuousOn G c u v hT orbitU orbitV hJoint k hτ0 hτT)) := hC t ht
    _ ≤ bound G c u v hT orbitU orbitV hJoint k hτ0 hτT := by
      unfold bound
      exact (le_abs_self _).trans (le_add_of_nonneg_right (by norm_num))

include hJoint in
theorem weighted_first_square_integrable (k : Bool) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t => t*(Y k t)^2) (Icc 0 τ) volume := by
  have hsub : Icc (0 : ℝ) τ⊆Icc 0 T := fun _ hx => ⟨hx.1,(hx.2.trans_lt hτT).le⟩
  have hY := (GeometricAuxiliaryFirstEnergyIntegrable.globalFirstEnergy_integrable G c u v hT orbitU orbitV δ hδ k).mono_set hsub
  have hm : StronglyMeasurable (fun t => t*(Y k t)^2) := stronglyMeasurable_id.mul
    ((GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy_stronglyMeasurable G c δ hδ u v hT orbitU orbitV k).pow 2)
  apply (hY.const_mul (bound G c u v hT orbitU orbitV hJoint k hτ0 hτT)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hn := (GeometricAuxiliaryIntrinsicScalarTime.globalEnergy_nonneg G c δ hδ u v hT orbitU orbitV k t).1
  rw [Real.norm_of_nonneg (mul_nonneg ht.1 (sq_nonneg _))]
  calc
    _ = (t*Y k t)*Y k t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (weighted_first_le_bound G c u v hT orbitU orbitV hJoint δ hδ k hτ0 hτT ht) hn

end
end YangMillsUniqueness.Geometry.GeometricWeightedFirstEnergySquare
