import YangMillsUniqueness.Geometry.UniformParentVelocityAbsorptionThreshold
import YangMillsUniqueness.Geometry.UniformParentNestedCutoff
import YangMillsUniqueness.Geometry.FixedRoughSmoothWeightedVelocityEstimate

/-! Genuine weighted source-velocity dissipation on every ball of the
SAME auxiliary cubic family at any positive parameter below the fixed
parent velocity threshold. Native smallness is derived, not assumed. -/
namespace YangMillsUniqueness.Geometry.UniformParentWeightedVelocityDissipation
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
  (δ : ℝ) (hδ : 0<δ) {T : ℝ} {z : Initial G c}
  (u v : Model.StruweTemporalSolution (setting G c) z T)
local notation "Family" => UniformParentCubicRealization.Family G c δ hδ u v
local notation "inside" => UniformParentCubicRealization.inside G c δ hδ u v
local notation "center" => UniformParentCubicRealization.center G c δ hδ u v
local notation "radius" => UniformParentCubicRealization.radius G c δ hδ u v
local notation "φ" => UniformParentNestedCutoff.phi G c δ hδ u v
local notation "flow" => GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v

include hδ in
omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem epsilon_lt_parent (hδv : δ≤UniformParentVelocityAbsorptionThreshold.delta G c)
    (i : Index G c) :
    UniformParentCubicRealization.epsilon rank δ<UniformParentVelocityAbsorptionThreshold.parentThreshold G c i :=
  (UniformParentVelocityAbsorptionThreshold.epsilon_le_half hδ.le).trans_lt
    ((show δ/2<δ by linarith).trans_le hδv |>.trans
      (UniformParentVelocityAbsorptionThreshold.delta_lt_parent G c i))

theorem native_lt_parent (hδv : δ≤UniformParentVelocityAbsorptionThreshold.delta G c)
    (k : Bool) (a : Family)
    (Q : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches a.1).U))
    (hQ : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches a.1).U,Q x∈G.carrier)
    (t : Icc (0 : ℝ) T) :
    ‖MetricPatchSubdomain.mapLp (CompactBundleCover.patches a.1) isOpen_ball (inside a) 2
      (MetricRoughGaugeLocalEquation.localCurvature G c a.1 Q hQ
        (CocycleFiniteCurvatureHilbert.curvature G c ((flow k).connection t)))‖<
      CutoffVelocityAbsorptionConstants.curvatureThreshold (rank := rank)
        (CompactBundleCover.centers a.1) (CompactBundleCover.patches a.1) := by
  have he := epsilon_lt_parent G c δ hδ hδv a.1
  cases k with
  | false => exact (FixedFrameUniformCurvatureSmallness.net_left_lt G c u v
      (UniformParentCubicRealization.epsilon_pos rank hδ) a Q hQ t).trans he
  | true => exact (FixedFrameUniformCurvatureSmallness.net_right_lt G c u v
      (UniformParentCubicRealization.epsilon_pos rank hδ) a Q hQ t).trans he

theorem phi_support (a : Family) : tsupport (φ a)⊆ball (center a) (radius a) := by
  simpa only [UniformParentNestedCutoff.cutoff,ite_eq_left rfl,ite_true] using
    UniformParentNestedCutoff.support_ball G c δ hδ u v a 0

theorem phi_smooth (a : Family) : ContDiff ℝ (⊤ : ℕ∞) (φ a) := (φ a).contDiff

variable (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
  (jointU : ∀ i j,ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ×Domain => (orbitU i).image w.1 w.2 j)
    (Ioo 0 T×ˢ(orbitU i).smoothDomain))
  (jointV : ∀ i j,ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ×Domain => (orbitV i).image w.1 w.2 j)
    (Ioo 0 T×ˢ(orbitV i).smoothDomain))
local notation "orbit" => GeometricAuxiliaryIntrinsicScalarEnergy.orbit G c u v orbitU orbitV

include jointU jointV in
theorem source_joint (k : Bool) (i : Index G c) (j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ×Domain => (orbit k i).image w.1 w.2 j)
      (Ioo 0 T×ˢ(orbit k i).smoothDomain) := by
  cases k with
  | false => exact jointU i j
  | true => exact jointV i j

/-- The literal full metric gradient dissipation of the actual proper
source P=∂t B. The gradient includes the connection and Christoffel terms. -/
def dissipation (k : Bool) (a : Family) (t : ℝ) : ℝ :=
  JointSmoothMetricCutoffVelocityDissipation.dissipation (CompactBundleCover.centers a.1)
    (orbit k a.1).image (φ a) t

theorem dissipation_eq_integral (k : Bool) (a : Family) (t : ℝ) :
    dissipation G c δ hδ u v orbitU orbitV k a t=
      ∫ x,(φ a x)^2*MetricOneFormCompactGreen.gradientDensity (CompactBundleCover.centers a.1)
        ((orbit k a.1).image t) (JointSmoothCurvatureTimeVariation.velocity (orbit k a.1).image t) x := rfl

def energy (k : Bool) (a : Family) (t : ℝ) : ℝ :=
  JointSmoothMetricCutoffVelocityEnergy.energy (orbit k a.1).open_domain (orbit k a.1).image
    (source_joint G c u v orbitU orbitV jointU jointV k a.1) (CompactBundleCover.patches a.1)
    (orbit k a.1).compact_within (φ a) (phi_smooth G c δ hδ u v a).continuous.continuousOn t

include jointU jointV in
theorem weighted_dissipation (hδv : δ≤UniformParentVelocityAbsorptionThreshold.delta G c)
    (k : Bool) (a : Family) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t => t*dissipation G c δ hδ u v orbitU orbitV k a t) (Icc 0 τ) volume∧
      τ*energy G c δ hδ u v orbitU orbitV jointU jointV k a τ+
        (∫ t in Icc 0 τ,t*dissipation G c δ hδ u v orbitU orbitV k a t)≤
          (1+CutoffVelocityAbsorptionConstants.energyConstant (rank := rank)
            (CompactBundleCover.centers a.1) (CompactBundleCover.patches a.1)*τ)*
              (∫ t in Icc 0 τ,energy G c δ hδ u v orbitU orbitV jointU jointV k a t)+
          τ*CutoffVelocityAbsorptionConstants.forcingConstant
            (CompactBundleCover.centers a.1) (CompactBundleCover.patches a.1)*
              (∫ t in Icc 0 τ,FixedRoughSmoothAnnularForcingTime.forcing (φ a) (orbit k a.1).image t) := by
  let o := orbit k a.1
  have hLie : ∀ t∈Ioo 0 T,∀ x∈o.smoothDomain,∀ j,o.image t x j∈G.lie :=
    fun t ht x hx j => o.lie t ⟨ht.1,ht.2.le⟩ x hx j
  have hImage : ∀ t∈Ioo 0 T,MetricRoughGaugeLocalEquation.localConnection G c a.1
      o.gauge.value.val o.gauge.derivative o.gauge.value.property
      ((setting G c).coefficient ((flow k).connection t)) =ᵐ[domainMeasure (CompactBundleCover.patches a.1).U]
        SmoothConnectionGauge.valueField (o.image t) :=
    fun t ht => o.equation t ⟨ht.1,ht.2.le⟩
  exact FixedRoughSmoothWeightedVelocityEstimate.weighted_dissipation G c a.1
    o.gauge.value.val o.gauge.derivative o.gauge.value.property (flow k)
    o.open_domain o.compact_within o.image (source_joint G c u v orbitU orbitV jointU jointV k a.1)
    hImage (φ a) (phi_smooth G c δ hδ u v a) o.gauge.weak_gradient hLie (φ a).hasCompactSupport
    isOpen_ball (inside a) (phi_support G c δ hδ u v a) hτ0 hτT
    (fun t ht => (native_lt_parent G c δ hδ u v hδv k a o.gauge.value.val o.gauge.value.property
      ⟨t,ht.1.le,(ht.2.trans hτT).le⟩).le)

include jointU jointV in
theorem weighted_dissipation_integrable (hδv : δ≤UniformParentVelocityAbsorptionThreshold.delta G c)
    (k : Bool) (a : Family) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t => t*∫ x,(φ a x)^2*
      MetricOneFormCompactGreen.gradientDensity (CompactBundleCover.centers a.1)
        ((orbit k a.1).image t) (JointSmoothCurvatureTimeVariation.velocity (orbit k a.1).image t) x)
      (Icc 0 τ) volume :=
  (weighted_dissipation G c δ hδ u v orbitU orbitV jointU jointV hδv k a hτ0 hτT).1

include jointU jointV in
theorem weighted_prefix (hδv : δ≤UniformParentVelocityAbsorptionThreshold.delta G c)
    (k : Bool) (a : Family) {τ t : ℝ} (hτT : τ<T) (ht : t∈Ioc 0 τ) :
    t*energy G c δ hδ u v orbitU orbitV jointU jointV k a t+
      (∫ s in Icc 0 t,s*dissipation G c δ hδ u v orbitU orbitV k a s)≤
        (1+CutoffVelocityAbsorptionConstants.energyConstant (rank := rank)
          (CompactBundleCover.centers a.1) (CompactBundleCover.patches a.1)*t)*
            (∫ s in Icc 0 t,energy G c δ hδ u v orbitU orbitV jointU jointV k a s)+
        t*CutoffVelocityAbsorptionConstants.forcingConstant
          (CompactBundleCover.centers a.1) (CompactBundleCover.patches a.1)*
            (∫ s in Icc 0 t,FixedRoughSmoothAnnularForcingTime.forcing (φ a) (orbit k a.1).image s) :=
  (weighted_dissipation G c δ hδ u v orbitU orbitV jointU jointV hδv k a ht.1 (ht.2.trans_lt hτT)).2

include jointU jointV in
theorem weighted_sum_integrable (hδv : δ≤UniformParentVelocityAbsorptionThreshold.delta G c)
    (k : Bool) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t => ∑ a : Family,t*dissipation G c δ hδ u v orbitU orbitV k a t)
      (Icc 0 τ) volume :=
  integrable_finsetSum _ (fun a _ =>
    (weighted_dissipation G c δ hδ u v orbitU orbitV jointU jointV hδv k a hτ0 hτT).1)

end
end YangMillsUniqueness.Geometry.UniformParentWeightedVelocityDissipation
