import YangMillsUniqueness.Geometry.GeometricPhysicalIntrinsicFirstTime
import YangMillsUniqueness.Geometry.GeometricAuxiliaryIntrinsicScalarChoice
import YangMillsUniqueness.Geometry.GeometricFiniteTemporalCutoffCover
import YangMillsUniqueness.Geometry.UniformParentVelocityAbsorptionThreshold

/-! A genuine finite source-P absorption-small ball/cutoff cover for the
SAME global intrinsic first energy, with all thresholds fixed first. -/
namespace YangMillsUniqueness.Geometry.GeometricAuxiliaryFirstTraceCover
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open IntrinsicFourTensorChartTransport IntrinsicNodeSourceIndependence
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
local notation "cap" => (fun i : Index G c => min (UniformSmoothCoulombBall.epsilon rank)
  (UniformParentVelocityAbsorptionThreshold.parentThreshold G c i))
local notation "hcap" => (fun i : Index G c => lt_min (UniformSmoothCoulombBall.epsilon_pos rank)
  (UniformParentVelocityAbsorptionThreshold.parentThreshold_pos G c i))

abbrev Family := GeometricFiniteTemporalCutoffCover.indices G c u v hT cap hcap orbitU orbitV

def datum (a : Family G c u v hT orbitU orbitV) :=
  GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV a
local notation "D" => datum G c u v hT orbitU orbitV
local notation "flow" => GeometricAuxiliaryIntrinsicScalarEnergy.flow G c u v

def output (k : Bool) (a : Family G c u v hT orbitU orbitV) :
    GeometricBallTemporalCoulomb.Output G c (D a).ball.index (D a).ball.inside (flow k) hT (D a).pair.initial := by
  cases k with
  | false => exact (D a).pair.left
  | true => exact (D a).pair.right

include orbitU orbitV in
theorem positive_orbit (k : Bool) (a : Family G c u v hT orbitU orbitV) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G
      (chartAt Domain (CompactBundleCover.centers (D a).ball.index) a.val)
      (GeometricPhysicalBallPath.connectionPath G c (D a).ball.index (D a).ball.inside (flow k) t) := by
  let o := GeometricAuxiliaryIntrinsicScalarEnergy.orbit G c u v orbitU orbitV k (D a).ball.index
  exact GeometricPhysicalBallSmoothOrbit.positive_representative G c (D a).ball.index (D a).ball.inside (flow k)
    o.gauge.value.val o.gauge.derivative o.gauge.weak_gradient o.gauge.value.property
    o.open_domain o.compact_within o.image o.smooth o.lie o.equation t ht

local notation "out" => output G c u v hT orbitU orbitV
local notation "hp" => positive_orbit G c u v hT orbitU orbitV

def nativeDatum (a : Family G c u v hT orbitU orbitV) :=
  GeometricPhysicalHodgeCutoffData.datum G c (D a).ball.index (D a).ball.inside u v
    (D a).pair.left (D a).pair.right (D a).datum

def cutoff (a : Family G c u v hT orbitU orbitV) := GeometricFiniteTemporalCutoffCover.PointData.cutoff G c (D a)
local notation "φ" => cutoff G c u v hT orbitU orbitV

theorem support (k : Bool) (a : Family G c u v hT orbitU orbitV) : tsupport (φ a)⊆
    (GeometricNormalizedNativeComponents.window G c (D a).ball.index (D a).ball.inside (flow k) (out k a)
      (nativeDatum G c u v hT orbitU orbitV a)).toWindow.image := by
  cases k with
  | false =>
    exact GeometricCommonPhysicalCurvatureCutoff.support_left G c (D a).ball.index (D a).ball.inside u v
      (D a).pair.left (D a).pair.right (nativeDatum G c u v hT orbitU orbitV a)
  | true =>
    exact GeometricCommonPhysicalCurvatureCutoff.support_right G c (D a).ball.index (D a).ball.inside u v
      (D a).pair.left (D a).pair.right (nativeDatum G c u v hT orbitU orbitV a)

def energy (k : Bool) (a : Family G c u v hT orbitU orbitV) : ℝ → ℝ :=
  GeometricPhysicalIntrinsicFirstTime.cutoffFirstEnergy G c (D a).ball.index (D a).ball.inside (flow k) (out k a)
    (φ a) (hp k a) (D a).ball.positive

theorem energy_nonneg (k : Bool) (a : Family G c u v hT orbitU orbitV) (t : ℝ) :
    0≤energy G c u v hT orbitU orbitV k a t :=
  (GeometricPhysicalIntrinsicFirstTime.cutoffFirstEnergy_bounds G c (D a).ball.index (D a).ball.inside (flow k) (out k a)
    (φ a) (hp k a) (D a).ball.positive t).1

def witness (k : Bool) (a : Family G c u v hT orbitU orbitV) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    NodeSource ((out k a).node t) := nodeSource (out k a) (hp k a) t ht

theorem source_integrable (k : Bool) (a : Family G c u v hT orbitU orbitV)
    (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    Integrable (fun y => (φ a) y^2*firstSourceDensity (p := CompactBundleCover.centers (D a).ball.index)
      (witness G c u v hT orbitU orbitV k a t ht).image y)
      (RiemannianChartVolume.coordinateMeasure (CompactBundleCover.centers (D a).ball.index)
        (ball (chartAt Domain (CompactBundleCover.centers (D a).ball.index) a.val) (D a).ball.radius)) := by
  have hi := IntrinsicThreeTensorEnergyTransport.actual_native_energy_integrable (CompactBundleCover.centers (D a).ball.index)
    (out k a) (hp k a) (D a).ball.positive (CompactBundleCover.patches (D a).ball.index) (D a).ball.inside
    (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩)
  have he := GeometricSmoothSourceScalarOverlap.nativeFirst_source_ae (CompactBundleCover.centers (D a).ball.index)
    (out k a) (hp k a) (D a).ball.positive (CompactBundleCover.patches (D a).ball.index) (D a).ball.inside t ht
    (witness G c u v hT orbitU orbitV k a t ht)
  have hs := hi.congr ((withDensity_absolutelyContinuous _ _).ae_eq he)
  exact hs.bdd_mul (c := 1) ((φ a).continuous.pow 2).aestronglyMeasurable (Eventually.of_forall fun y => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hn : 0≤(φ a) y := (φ a).nonneg
    have hl : (φ a) y≤1 := (φ a).le_one
    simpa only [sq,one_mul] using mul_self_le_mul_self hn hl)

theorem energy_source (k : Bool) (a : Family G c u v hT orbitU orbitV)
    (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    energy G c u v hT orbitU orbitV k a t=
      ∫ y,(φ a) y^2*firstSourceDensity (p := CompactBundleCover.centers (D a).ball.index)
        (witness G c u v hT orbitU orbitV k a t ht).image y
      ∂RiemannianChartVolume.coordinateMeasure (CompactBundleCover.centers (D a).ball.index)
        (ball (chartAt Domain (CompactBundleCover.centers (D a).ball.index) a.val) (D a).ball.radius) := by
  rw [RiemannianChartVolume.coordinate_integral]
  have h := GeometricAuxiliaryIntrinsicScalarTime.nativeFirstEnergy_source_Icc (CompactBundleCover.patches (D a).ball.index)
    (D a).ball.inside (out k a) (hp k a) (D a).ball.positive (fun y => (φ a) y^2)
    ((φ a).continuous.pow 2).continuousOn t ht (witness G c u v hT orbitU orbitV k a t ht)
  simpa only [energy,GeometricPhysicalIntrinsicFirstTime.cutoffFirstEnergy,smul_eq_mul,mul_assoc] using h


def weight (a : Family G c u v hT orbitU orbitV) : M → ℝ :=
  GeometricFiniteTemporalCutoffCover.PointData.value G c (D a)

variable (δ : ℝ) (hδ : 0<δ)
local notation "globalDensity" => GeometricAuxiliaryIntrinsicScalarEnergy.firstDensity G c δ hδ u v hT orbitU orbitV
local notation "Y" => GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy G c δ hδ u v hT orbitU orbitV
local notation "W" => weight G c u v hT orbitU orbitV

theorem weighted_global_integrable (k : Bool) (a : Family G c u v hT orbitU orbitV)
    (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    Integrable (fun x => W a x^2*globalDensity k t ht x) RiemannianVolume.volume := by
  have hf := GeometricAuxiliaryIntrinsicScalarEnergy.first_integrable G c δ hδ u v hT orbitU orbitV k t ht
  have hc := (GeometricFiniteTemporalCutoffCover.PointData.smooth_value G c (D a)).continuous
  exact hf.bdd_mul (c := 1) (hc.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hn : 0≤W a x := GeometricFiniteTemporalCutoffCover.PointData.value_nonneg G c (D a) x
    have hl : W a x≤1 := GeometricFiniteTemporalCutoffCover.PointData.value_le_one G c (D a) x
    simpa only [sq,one_mul] using mul_self_le_mul_self hn hl)

/-- Literal metric-volume matching on the actual selected ball. -/
theorem energy_global_integral (k : Bool) (a : Family G c u v hT orbitU orbitV)
    (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    energy G c u v hT orbitU orbitV k a t=
      ∫ x,W a x^2*globalDensity k t ht x ∂RiemannianVolume.volume := by
  let p := CompactBundleCover.centers (D a).ball.index
  let sb := GeometricBallSmoothEquation.patch G c (D a).ball.index (D a).ball.inside
  have hreal := RiemannianPatchIntegral.realization sb
    (fun x => W a x^2*globalDensity k t ht x)
    (fun y => (φ a) y^2*firstSourceDensity (p := p) (witness G c u v hT orbitU orbitV k a t ht).image y)
    (source_integrable G c u v hT orbitU orbitV k a t ht) (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have hx : (chartAt Domain p).symm y∈sb.region := ⟨y,hy,rfl⟩
      have hw := GeometricFiniteTemporalCutoffCover.cover_cutoff_inverse G c u v hT cap hcap orbitU orbitV a hy
      change W a ((chartAt Domain p).symm y)=(φ a) y at hw
      have hd := (GeometricAuxiliaryIntrinsicScalarChoice.density_eq_actual_source G c δ hδ u v hT orbitU orbitV
        k (D a).ball.index (D a).ball.inside (out k a) (hp k a) (D a).ball.positive t ht
        (witness G c u v hT orbitU orbitV k a t ht) hx).1
      rw [(chartAt Domain p).right_inv
        ((CompactBundleCover.patches (D a).ball.index).patch_target ((D a).ball.inside hy))] at hd
      change W a ((chartAt Domain p).symm y)^2*globalDensity k t ht ((chartAt Domain p).symm y)=_
      rw [hw,hd])
  have hz : ∀ x,x∉sb.region → W a x^2*globalDensity k t ht x=0 := by
    intro x hx
    have hw := GeometricFiniteTemporalCutoffCover.PointData.vanishes G c (D a) hx
    change (GeometricFiniteTemporalCutoffCover.PointData.value G c (D a) x)^2*_=0
    rw [hw,zero_pow (by decide : 2≠0),zero_mul]
  exact (energy_source G c u v hT orbitU orbitV k a t ht).trans
    (hreal.2.symm.trans (setIntegral_eq_integral_of_forall_compl_eq_zero hz))

theorem globalFirstEnergy_le_positive (k : Bool) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    GeometricAuxiliaryIntrinsicScalarEnergy.firstEnergy G c δ hδ u v hT orbitU orbitV k t ht≤
      ∑ a : Family G c u v hT orbitU orbitV,energy G c u v hT orbitU orbitV k a t := by
  have hi := integrable_finsetSum Finset.univ (fun (a : Family G c u v hT orbitU orbitV) _ =>
    weighted_global_integrable G c u v hT orbitU orbitV δ hδ k a t ht)
  have hpoint (x : M) : globalDensity k t ht x≤
      ∑ a : Family G c u v hT orbitU orbitV,W a x^2*globalDensity k t ht x := by
    obtain ⟨a,ha⟩ := GeometricFiniteTemporalCutoffCover.covers G c u v hT cap hcap orbitU orbitV x
    have hw : W a x=1 := GeometricFiniteTemporalCutoffCover.PointData.plateau_one G c (D a) ha
    have hs := Finset.single_le_sum (s := Finset.univ)
      (f := fun b : Family G c u v hT orbitU orbitV => W b x^2*globalDensity k t ht x)
      (fun b _ => mul_nonneg (sq_nonneg _)
        (GeometricAuxiliaryIntrinsicScalarEnergy.density_nonneg G c δ hδ u v hT orbitU orbitV k t ht x).1)
      (Finset.mem_univ a)
    simpa only [hw,one_pow,one_mul] using hs
  have h := integral_mono (GeometricAuxiliaryIntrinsicScalarEnergy.first_integrable G c δ hδ u v hT orbitU orbitV k t ht) hi hpoint
  rw [integral_finsetSum Finset.univ (fun a _ => weighted_global_integrable G c u v hT orbitU orbitV δ hδ k a t ht)] at h
  exact h.trans_eq (Finset.sum_congr rfl (fun a _ => (energy_global_integral G c u v hT orbitU orbitV δ hδ k a t ht).symm))

/-- A genuine finite sum of actual local energies; no cardinality multiplier
or uniform-overlap assertion is inserted for this adaptive cutoff family. -/
theorem globalFirstEnergy_le (k : Bool) (t : ℝ) :
    Y k t≤∑ a : Family G c u v hT orbitU orbitV,energy G c u v hT orbitU orbitV k a t := by
  by_cases ht : t∈Ioc 0 T
  · rw [GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy,dite_eq_left ht]
    exact globalFirstEnergy_le_positive G c u v hT orbitU orbitV δ hδ k ⟨t,ht.1.le,ht.2⟩ ht.1
  · rw [GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy,dite_eq_right ht]
    exact Finset.sum_nonneg (fun a _ => energy_nonneg G c u v hT orbitU orbitV k a t)

/-- Actual smallness in every fixed proper source frame on precisely the
selected physical ball, with no smallness or source-norm comparison premise. -/
theorem source_small (k : Bool) (a : Family G c u v hT orbitU orbitV) (t : Icc (0 : ℝ) T) :
    let o := GeometricAuxiliaryIntrinsicScalarEnergy.orbit G c u v orbitU orbitV k (D a).ball.index
    ‖MetricPatchSubdomain.mapLp (CompactBundleCover.patches (D a).ball.index) isOpen_ball (D a).ball.inside 2
      (MetricRoughGaugeLocalEquation.localCurvature G c (D a).ball.index o.gauge.value.val o.gauge.value.property
        (CocycleFiniteCurvatureHilbert.curvature G c ((flow k).connection t)))‖<
      UniformParentVelocityAbsorptionThreshold.parentThreshold G c (D a).ball.index := by
  dsimp only
  let o := GeometricAuxiliaryIntrinsicScalarEnergy.orbit G c u v orbitU orbitV k (D a).ball.index
  have hn := FixedFrameUniformCurvatureSmallness.norm_ball_path_eq G c (D a).ball.index
    o.gauge.value.val o.gauge.value.property (flow k) (D a).ball.inside t
  have hs : ‖GeometricPhysicalBallPath.curvaturePath G c (D a).ball.index (D a).ball.inside (flow k) t‖<cap (D a).ball.index := by
    cases k with
    | false => exact (D a).small_left t
    | true => exact (D a).small_right t
  exact hn.trans_lt (hs.trans_le (min_le_right _ _))

end
end YangMillsUniqueness.Geometry.GeometricAuxiliaryFirstTraceCover
