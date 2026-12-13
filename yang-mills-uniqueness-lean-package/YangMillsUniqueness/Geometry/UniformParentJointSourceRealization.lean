import YangMillsUniqueness.Geometry.FixedRoughSmoothIntrinsicFirstEnergy
import YangMillsUniqueness.Geometry.FixedFrameUniformCurvatureSmallness
import YangMillsUniqueness.Geometry.MetricSourceCurvatureReactionEstimate
import YangMillsUniqueness.Geometry.MetricCurvatureSecondTrace
import YangMillsUniqueness.Geometry.UniformParentNestedSourceEnergy

/-! Actual fixed-frame curvature and joint-source witnesses for the SAME
selected cubic-family nodes. Joint smooth orbit remains structural input;
no source PDE or source-compatibility estimate is assumed. -/
namespace YangMillsUniqueness.Geometry.UniformParentJointSourceRealization
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open IntrinsicFourTensorChartTransport IntrinsicNodeSourceIndependence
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
  (δ : ℝ) (hδ : 0<δ) {T : ℝ} {z : Initial G c}
  (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
local notation "Family" => UniformParentCubicRealization.Family G c δ hδ u v
local notation "flow" => GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v
local notation "orbit" => GeometricAuxiliaryIntrinsicScalarEnergy.orbit G c u v orbitU orbitV
local notation "output" => GeometricAuxiliaryIntrinsicScalarEnergy.output G c δ hδ u v hT orbitU orbitV
local notation "inside" => UniformParentCubicRealization.inside G c δ hδ u v
local notation "center" => UniformParentCubicRealization.center G c δ hδ u v
local notation "radius" => UniformParentCubicRealization.radius G c δ hδ u v

/-- The SAME retained orbit image is jointly smooth on its actual strip. -/
def Joint : Prop := ∀ (k : Bool) (i : Index G c) (j : Fin 4),
  ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ×Domain => (orbit k i).image w.1 w.2 j)
    (Ioo 0 T×ˢ(orbit k i).smoothDomain)

variable (k : Bool) (a : UniformParentCubicRealization.Family G c δ hδ u v)
local notation "μ" => domainMeasure (ball (center a) (radius a))

def nativeCurvature (t : ℝ) :=
  MetricPatchSubdomain.mapLp (W := ball (center a) (radius a)) (CompactBundleCover.patches a.1) isOpen_ball (inside a) 2
    (MetricRoughGaugeLocalEquation.localCurvature G c a.1 (orbit k a.1).gauge.value.val (orbit k a.1).gauge.value.property
      (CocycleFiniteCurvatureHilbert.curvature G c ((flow k).connection t)))

theorem native_curvature_lt (t : Icc (0 : ℝ) T) :
    ‖nativeCurvature G c δ hδ u v orbitU orbitV k a t‖<UniformParentCubicRealization.epsilon rank δ := by
  cases k with
  | false => exact (FixedFrameUniformCurvatureSmallness.net_left_lt G c u v
      (UniformParentCubicRealization.epsilon_pos rank hδ) a (orbitU a.1).gauge.value.val
      (orbitU a.1).gauge.value.property t)
  | true => exact (FixedFrameUniformCurvatureSmallness.net_right_lt G c u v
      (UniformParentCubicRealization.epsilon_pos rank hδ) a (orbitV a.1).gauge.value.val
      (orbitV a.1).gauge.value.property t)

variable (hJoint : Joint G c u v orbitU orbitV)

include hJoint in
theorem native_curvature_ae {t : ℝ} (ht : t∈Ioo 0 T) :
    nativeCurvature G c δ hδ u v orbitU orbitV k a t =ᵐ[μ]
      SmoothConnectionGauge.curvatureField (((orbit k a.1).image) t) := by
  apply (MetricPatchSubdomain.mapLp_ae (CompactBundleCover.patches a.1) isOpen_ball (inside a) 2 _).trans
  exact ae_restrict_of_ae_restrict_of_subset (inside a)
    (ActualSourceCurvatureReaction.native_curvature_ae G c a.1
      (orbit k a.1).gauge.value.val (orbit k a.1).gauge.derivative (orbit k a.1).gauge.value.property (flow k)
      (orbit k a.1).open_domain (orbit k a.1).compact_within ((orbit k a.1).image) (hJoint k a.1) (orbit k a.1).gauge.weak_gradient
      (fun t ht => (orbit k a.1).equation t ⟨ht.1,ht.2.le⟩) ht)

def source (t : Icc (0 : ℝ) T) (ht : (t : ℝ)∈Ioo 0 T) : NodeSource ((output k a).node t) :=
  FixedRoughSmoothIntrinsicFirstEnergy.source G c a.1 (inside a) (flow k)
    (orbit k a.1).gauge.value.val (orbit k a.1).gauge.derivative (orbit k a.1).gauge.weak_gradient (orbit k a.1).gauge.value.property
    (orbit k a.1).open_domain (orbit k a.1).compact_within ((orbit k a.1).image) (hJoint k a.1)
    (fun t ht => (orbit k a.1).lie t ⟨ht.1,ht.2.le⟩)
    (fun t ht => (orbit k a.1).equation t ⟨ht.1,ht.2.le⟩) (output k a) t ht

include hJoint in
theorem image_smoothOn (t : ℝ) (ht : t∈Ioo 0 T) (j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ((orbit k a.1).image) t x j) (ball (center a) (radius a)) :=
  (JointSmoothSourceVelocity.spatial_smooth ((orbit k a.1).image) (hJoint k a.1) ht j).mono
    ((inside a).trans (((CompactBundleCover.patches a.1)).patch_compact.trans (orbit k a.1).compact_within))

theorem image_lie (t : ℝ) (ht : t∈Ioo 0 T) {x : Domain} (hx : x∈ball (center a) (radius a))
    (j : Fin 4) : ((orbit k a.1).image) t x j∈G.lie :=
  (orbit k a.1).lie t ⟨ht.1,ht.2.le⟩ x ((orbit k a.1).compact_within (((CompactBundleCover.patches a.1)).patch_compact ((inside a) hx))) j

include hJoint in
theorem source_germ (t : Icc (0 : ℝ) T) (ht : (t : ℝ)∈Ioo 0 T)
    {x : Domain} (hx : x∈((CompactBundleCover.patches a.1)).U) (j : Fin 4) :
    (fun y => (source G c δ hδ u v hT orbitU orbitV k a hJoint t ht).image y j)=ᶠ[𝓝 x]
      fun y => ((orbit k a.1).image) t y j :=
  FixedRoughSmoothSourceCurvatureTrace.extension_germ G c a.1 (orbit k a.1).open_domain (orbit k a.1).compact_within ((orbit k a.1).image) t hx j

include hJoint in
theorem first_component_eq (t : Icc (0 : ℝ) T) (ht : (t : ℝ)∈Ioo 0 T)
    {x : Domain} (hx : x∈((CompactBundleCover.patches a.1)).U) (n i j : Fin 4) :
    MetricChristoffelCurvature.derivativeCurvature (metric (CompactBundleCover.centers a.1))
      (source G c δ hδ u v hT orbitU orbitV k a hJoint t ht).image x n i j=
      MetricChristoffelCurvature.derivativeCurvature (metric (CompactBundleCover.centers a.1)) (((orbit k a.1).image) t) x n i j :=
  MetricCurvatureSecondTrace.first_eq_of_germs (CompactBundleCover.centers a.1) _ _
    (source_germ G c δ hδ u v hT orbitU orbitV k a hJoint t ht hx) n i j

include hJoint in
theorem second_component_eq (t : Icc (0 : ℝ) T) (ht : (t : ℝ)∈Ioo 0 T)
    {x : Domain} (hx : x∈((CompactBundleCover.patches a.1)).U) (i j n m : Fin 4) :
    NodeIntrinsicCurvatureDerivative.secondSource (p := (CompactBundleCover.centers a.1))
      (source G c δ hδ u v hT orbitU orbitV k a hJoint t ht).image x i j n m=
      NodeIntrinsicCurvatureDerivative.secondSource (p := (CompactBundleCover.centers a.1)) (((orbit k a.1).image) t) x i j n m :=
  MetricCurvatureSecondTrace.second_eq_of_germs (CompactBundleCover.centers a.1) _ _
    (source_germ G c δ hδ u v hT orbitU orbitV k a hJoint t ht hx) i j n m

include hJoint in
theorem first_density_eq (t : Icc (0 : ℝ) T) (ht : (t : ℝ)∈Ioo 0 T)
    {x : Domain} (hx : x∈((CompactBundleCover.patches a.1)).U) :
    firstSourceDensity (p := (CompactBundleCover.centers a.1)) (source G c δ hδ u v hT orbitU orbitV k a hJoint t ht).image x=
      firstSourceDensity (p := (CompactBundleCover.centers a.1)) (((orbit k a.1).image) t) x := by
  exact FixedRoughSmoothIntrinsicFirstEnergy.extension_firstSourceDensity_eq G c a.1
    (orbit k a.1).open_domain (orbit k a.1).compact_within ((orbit k a.1).image) t hx

include hJoint in
theorem second_density_eq (t : Icc (0 : ℝ) T) (ht : (t : ℝ)∈Ioo 0 T)
    {x : Domain} (hx : x∈((CompactBundleCover.patches a.1)).U) :
    IntrinsicFourTensorEnergy.sourceDensity (p := (CompactBundleCover.centers a.1))
      (source G c δ hδ u v hT orbitU orbitV k a hJoint t ht).image x=
      IntrinsicFourTensorEnergy.sourceDensity (p := (CompactBundleCover.centers a.1)) (((orbit k a.1).image) t) x := by
  have he := second_component_eq G c δ hδ u v hT orbitU orbitV k a hJoint t ht hx
  have hf : (fun n l i j => NodeIntrinsicCurvatureDerivative.secondSource (p := (CompactBundleCover.centers a.1))
      (source G c δ hδ u v hT orbitU orbitV k a hJoint t ht).image x i j l n)=
      fun n l i j => NodeIntrinsicCurvatureDerivative.secondSource (p := (CompactBundleCover.centers a.1)) (((orbit k a.1).image) t) x i j l n :=
    funext (fun n => funext (fun l => funext (fun i => funext (fun j => he i j l n))))
  unfold IntrinsicFourTensorEnergy.sourceDensity
  rw [hf]


/-- Literal space-time germ of the actual compact spatial extension. -/
theorem extension_joint_germ (t : ℝ) {x : Domain}
    (hx : x∈(CompactBundleCover.patches a.1).U) (j : Fin 4) :
    (fun w : ℝ×Domain => FixedRoughSmoothSourcePDE.extension G c a.1
      (orbit k a.1).open_domain (orbit k a.1).compact_within (orbit k a.1).image w.1 w.2 j)=ᶠ[𝓝 (t,x)]
      fun w => (orbit k a.1).image w.1 w.2 j := by
  filter_upwards [continuousAt_snd.eventually ((CompactBundleCover.patches a.1).open_patch.mem_nhds hx)] with w hw
  exact CompactPatchSmoothExtension.extend_eq (CompactBundleCover.patches a.1).compact
    (orbit k a.1).open_domain (orbit k a.1).compact_within ((orbit k a.1).image w.1)
    ((CompactBundleCover.patches a.1).patch_compact hw) j

theorem extension_velocity_eq (t : ℝ) {x : Domain}
    (hx : x∈(CompactBundleCover.patches a.1).U) (j : Fin 4) :
    JointSmoothCurvatureTimeVariation.velocity
      (FixedRoughSmoothSourcePDE.extension G c a.1
        (orbit k a.1).open_domain (orbit k a.1).compact_within (orbit k a.1).image) t x j=
      JointSmoothCurvatureTimeVariation.velocity (orbit k a.1).image t x j :=
  (JointSmoothCurvatureTimeVariation.velocity_germ
    (extension_joint_germ G c δ hδ u v orbitU orbitV k a t hx) j).self_of_nhds

theorem extension_velocity_gradient_eq (t : ℝ) {x : Domain}
    (hx : x∈(CompactBundleCover.patches a.1).U) (n j : Fin 4) :
    MetricCurvatureNoether.oneDerivative (metric (CompactBundleCover.centers a.1))
      (FixedRoughSmoothSourcePDE.extension G c a.1 (orbit k a.1).open_domain
        (orbit k a.1).compact_within (orbit k a.1).image t)
      (JointSmoothCurvatureTimeVariation.velocity
        (FixedRoughSmoothSourcePDE.extension G c a.1 (orbit k a.1).open_domain
          (orbit k a.1).compact_within (orbit k a.1).image) t) x n j=
      MetricCurvatureNoether.oneDerivative (metric (CompactBundleCover.centers a.1))
        ((orbit k a.1).image t) (JointSmoothCurvatureTimeVariation.velocity (orbit k a.1).image t) x n j := by
  have he := extension_joint_germ G c δ hδ u v orbitU orbitV k a t hx
  have hD := (JointSmoothCurvatureTimeVariation.covariant_germ he
    (JointSmoothCurvatureTimeVariation.velocity_germ he j) n).self_of_nhds
  dsimp only at hD
  unfold MetricCurvatureNoether.oneDerivative
  rw [hD]
  congr 1
  exact Finset.sum_congr rfl (fun l _ => congrArg
    (fun q : MatrixFiber rank => MetricChristoffelCurvature.christoffel
      (metric (CompactBundleCover.centers a.1)) x l n j • q)
        (extension_velocity_eq G c δ hδ u v orbitU orbitV k a t hx l))

include hJoint in
theorem first_coordinate_integral_eq (t : Icc (0 : ℝ) T) (ht : (t : ℝ)∈Ioo 0 T)
    (χ : Domain → ℝ) :
    (∫ x,RiemannianChartVolume.density (CompactBundleCover.centers a.1) x*χ x^2*
      firstSourceDensity (p := CompactBundleCover.centers a.1)
        (source G c δ hδ u v hT orbitU orbitV k a hJoint t ht).image x ∂μ)=
      ∫ x,RiemannianChartVolume.density (CompactBundleCover.centers a.1) x*χ x^2*
        firstSourceDensity (p := CompactBundleCover.centers a.1) ((orbit k a.1).image t) x ∂μ := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [first_density_eq G c δ hδ u v hT orbitU orbitV k a hJoint t ht ((inside a) hx)]

include hJoint in
theorem second_coordinate_integral_eq (t : Icc (0 : ℝ) T) (ht : (t : ℝ)∈Ioo 0 T)
    (χ : Domain → ℝ) :
    (∫ x,RiemannianChartVolume.density (CompactBundleCover.centers a.1) x*χ x^2*
      IntrinsicFourTensorEnergy.sourceDensity (p := CompactBundleCover.centers a.1)
        (source G c δ hδ u v hT orbitU orbitV k a hJoint t ht).image x ∂μ)=
      ∫ x,RiemannianChartVolume.density (CompactBundleCover.centers a.1) x*χ x^2*
        IntrinsicFourTensorEnergy.sourceDensity (p := CompactBundleCover.centers a.1) ((orbit k a.1).image t) x ∂μ := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [second_density_eq G c δ hδ u v hT orbitU orbitV k a hJoint t ht ((inside a) hx)]

include hJoint in
theorem firstLocal_eq_image (t : Icc (0 : ℝ) T) (ht : (t : ℝ)∈Ioo 0 T) (j : Fin 3) :
    UniformParentNestedSourceEnergy.firstLocal G c δ hδ u v hT orbitU orbitV k t
      (fun a' => source G c δ hδ u v hT orbitU orbitV k a' hJoint t ht) j a=
      ∫ x,RiemannianChartVolume.density (CompactBundleCover.centers a.1) x*
        (UniformParentNestedCutoff.cutoff G c δ hδ u v a j x)^2*
        firstSourceDensity (p := CompactBundleCover.centers a.1) ((orbit k a.1).image t) x ∂μ :=
  first_coordinate_integral_eq G c δ hδ u v hT orbitU orbitV k a hJoint t ht
    (UniformParentNestedCutoff.cutoff G c δ hδ u v a j)

include hJoint in
theorem secondLocal_eq_image (t : Icc (0 : ℝ) T) (ht : (t : ℝ)∈Ioo 0 T) (j : Fin 3) :
    UniformParentNestedSourceEnergy.secondLocal G c δ hδ u v hT orbitU orbitV k t
      (fun a' => source G c δ hδ u v hT orbitU orbitV k a' hJoint t ht) j a=
      ∫ x,RiemannianChartVolume.density (CompactBundleCover.centers a.1) x*
        (UniformParentNestedCutoff.cutoff G c δ hδ u v a j x)^2*
        IntrinsicFourTensorEnergy.sourceDensity (p := CompactBundleCover.centers a.1) ((orbit k a.1).image t) x ∂μ :=
  second_coordinate_integral_eq G c δ hδ u v hT orbitU orbitV k a hJoint t ht
    (UniformParentNestedCutoff.cutoff G c δ hδ u v a j)

end
end YangMillsUniqueness.Geometry.UniformParentJointSourceRealization
