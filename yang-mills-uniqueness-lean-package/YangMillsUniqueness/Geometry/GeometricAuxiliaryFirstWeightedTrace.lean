import YangMillsUniqueness.Geometry.GeometricAuxiliaryFirstTraceCover
import YangMillsUniqueness.Geometry.FixedRoughSmoothIntrinsicFirstComparison

/-! The SAME global intrinsic first energy has vanishing time-weighted
initial trace from genuine local source-P estimates and an actual finite
absorption-small cover. No energy trace or time-integrability contract. -/
namespace YangMillsUniqueness.Geometry.GeometricAuxiliaryFirstWeightedTrace
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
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
  {T : ℝ} {z : Initial G c}
  (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)

variable
  (jointU : ∀ i j,ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ×Domain => (orbitU i).image w.1 w.2 j)
    (Ioo 0 T×ˢ(orbitU i).smoothDomain))
  (jointV : ∀ i j,ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ×Domain => (orbitV i).image w.1 w.2 j)
    (Ioo 0 T×ˢ(orbitV i).smoothDomain))
local notation "flow" => GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v
local notation "orbit" => GeometricAuxiliaryIntrinsicScalarEnergy.orbit G c u v orbitU orbitV
local notation "Family" => GeometricAuxiliaryFirstTraceCover.Family G c u v hT orbitU orbitV
local notation "D" => GeometricAuxiliaryFirstTraceCover.datum G c u v hT orbitU orbitV
local notation "out" => GeometricAuxiliaryFirstTraceCover.output G c u v hT orbitU orbitV
local notation "hp" => GeometricAuxiliaryFirstTraceCover.positive_orbit G c u v hT orbitU orbitV
local notation "φ" => GeometricAuxiliaryFirstTraceCover.cutoff G c u v hT orbitU orbitV
local notation "E" => GeometricAuxiliaryFirstTraceCover.energy G c u v hT orbitU orbitV

include jointU jointV in
theorem joint (k : Bool) (i : Index G c) (j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ×Domain => (orbit k i).image w.1 w.2 j)
      (Ioo 0 T×ˢ(orbit k i).smoothDomain) := by
  cases k with
  | false => exact jointU i j
  | true => exact jointV i j

include jointU jointV in
theorem local_weighted_trace_zero (k : Bool) (a : Family) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    Tendsto (fun t => t*E k a t) (𝓝[Icc 0 τ] 0) (𝓝 0) := by
  let o := orbit k (D a).ball.index
  have hLie : ∀ t∈Ioo 0 T,∀ x∈o.smoothDomain,∀ j,o.image t x j∈G.lie :=
    fun t ht x hx j => o.lie t ⟨ht.1,ht.2.le⟩ x hx j
  have hImage : ∀ t∈Ioo 0 T,MetricRoughGaugeLocalEquation.localConnection G c (D a).ball.index
      o.gauge.value.val o.gauge.derivative o.gauge.value.property
      ((setting G c).coefficient ((flow k).connection t)) =ᵐ[domainMeasure (CompactBundleCover.patches (D a).ball.index).U]
        SmoothConnectionGauge.valueField (o.image t) :=
    fun t ht => o.equation t ⟨ht.1,ht.2.le⟩
  have hs : ∀ t∈Ioo 0 τ,
      ‖MetricPatchSubdomain.mapLp (CompactBundleCover.patches (D a).ball.index) isOpen_ball (D a).ball.inside 2
        (MetricRoughGaugeLocalEquation.localCurvature G c (D a).ball.index o.gauge.value.val o.gauge.value.property
          (CocycleFiniteCurvatureHilbert.curvature G c ((flow k).connection t)))‖≤
        CutoffVelocityAbsorptionConstants.curvatureThreshold (rank := rank)
          (CompactBundleCover.centers (D a).ball.index) (CompactBundleCover.patches (D a).ball.index) := by
    intro t ht
    exact (GeometricAuxiliaryFirstTraceCover.source_small G c u v hT orbitU orbitV k a
      ⟨t,ht.1.le,(ht.2.trans hτT).le⟩).le
  exact FixedRoughSmoothIntrinsicFirstComparison.weighted_trace_zero G c (D a).ball.index (D a).ball.inside
    (flow k) o.gauge.value.val o.gauge.derivative o.gauge.weak_gradient o.gauge.value.property
    o.open_domain o.compact_within o.image (joint G c u v orbitU orbitV jointU jointV k (D a).ball.index)
    hLie hImage (out k a) (GeometricAuxiliaryFirstTraceCover.nativeDatum G c u v hT orbitU orbitV a) (φ a)
    (GeometricAuxiliaryFirstTraceCover.support G c u v hT orbitU orbitV k a) (hp k a) (D a).ball.positive
    hτ0 hτT hs

variable (δ : ℝ) (hδ : 0<δ)
local notation "Y" => GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy G c δ hδ u v hT orbitU orbitV

include jointU jointV in
theorem global_weighted_trace_zero (k : Bool) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    Tendsto (fun t => t*Y k t) (𝓝[Icc 0 τ] 0) (𝓝 0) := by
  have hsum : Tendsto (fun t => ∑ a : Family,t*E k a t) (𝓝[Icc 0 τ] 0) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun a _ => local_weighted_trace_zero G c u v hT orbitU orbitV jointU jointV k a hτ0 hτT)
  apply squeeze_zero' _ _ hsum
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg ht.1 (GeometricAuxiliaryIntrinsicScalarTime.globalEnergy_nonneg G c δ hδ u v hT orbitU orbitV k t).1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (mul_le_mul_of_nonneg_left
      (GeometricAuxiliaryFirstTraceCover.globalFirstEnergy_le G c u v hT orbitU orbitV δ hδ k t) ht.1).trans_eq
        (Finset.mul_sum Finset.univ (fun a : Family => E k a t) t)

end
end YangMillsUniqueness.Geometry.GeometricAuxiliaryFirstWeightedTrace
