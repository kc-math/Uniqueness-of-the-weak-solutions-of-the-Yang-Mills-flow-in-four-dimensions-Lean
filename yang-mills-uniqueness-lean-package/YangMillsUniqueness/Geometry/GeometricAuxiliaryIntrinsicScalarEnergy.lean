import YangMillsUniqueness.Geometry.GeometricSmoothSourceScalarOverlap
import YangMillsUniqueness.Geometry.UniformParentCubicRealization
import YangMillsUniqueness.Geometry.BundleOverlapWindows
import YangMillsUniqueness.Geometry.FiniteCoverIntegral

/-! Actual intrinsic scalar gluing on the SAME auxiliary uniform net.
Only per-positive-time spatial statements are constructed here. -/
namespace YangMillsUniqueness.Geometry.GeometricAuxiliaryIntrinsicScalarEnergy
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open IntrinsicFourTensorChartTransport IntrinsicNodeSourceIndependence
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

namespace Multiplicity
variable {X J : Type*} [MeasurableSpace X] [Fintype J]
  (μ : Measure X) (U : J → Set X) (hU : ∀ a,MeasurableSet (U a))
  (f : X → ℝ)

omit [MeasurableSpace X] in
theorem sum_indicator (x : X) : (∑ a : J,(U a).indicator f x)=
    (Fintype.card {a : J // x∈U a} : ℝ)*f x := by
  classical
  calc
    _ = ∑ a∈Finset.univ.filter (fun a : J => x∈U a),f x := by
      simp only [Finset.sum_filter,Set.indicator_apply]
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,Fintype.card_subtype]

include hU in
theorem upper (hf : Integrable f μ) (hfi : ∀ a,IntegrableOn f (U a) μ)
    (hpos : ∀ x,0≤f x) (N : ℕ) (hN : ∀ x,Fintype.card {a : J // x∈U a}≤N) :
    (∑ a : J,∫ x in U a,f x ∂μ)≤(N : ℝ)*∫ x,f x ∂μ := by
  have hi (a : J) : Integrable ((U a).indicator f) μ := (hfi a).integrable_indicator (hU a)
  have he : (∫ x,(∑ a : J,(U a).indicator f x) ∂μ)=∑ a : J,∫ x in U a,f x ∂μ := by
    rw [integral_finsetSum _ (fun a _ => hi a)]
    exact Finset.sum_congr rfl (fun a _ => integral_indicator (hU a))
  have hp (x : X) : (∑ a : J,(U a).indicator f x)≤(N : ℝ)*f x := by
    rw [sum_indicator]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN x) (hpos x)
  have h := integral_mono (integrable_finsetSum _ (fun a _ => hi a)) (hf.const_mul (N : ℝ)) hp
  rwa [he,integral_const_mul] at h

end Multiplicity

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem source_density_nonneg (p : M) (B : MatrixConnection rank) {x : Domain}
    (hx : x∈(chartAt Domain p).target) :
    0≤firstSourceDensity (p := p) B x ∧ 0≤IntrinsicFourTensorEnergy.sourceDensity (p := p) B x :=
  ⟨IntrinsicThreeTensorChartTransport.three_nonneg p hx _,IntrinsicFourTensorEnergy.four_nonneg p hx _⟩

section PointAgreement
variable (i j : Index G c) {bL bR : Domain} {rL rR : ℝ}
  (hBL : ball bL rL⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
  (hBR : ball bR rR⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) j).U)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {PL : DiscreteRelativeGenerator.Node G bL rL} {PR : DiscreteRelativeGenerator.Node G bR rR}
  (U : GeometricBallTemporalCoulomb.Output G c i hBL u hT PL)
  (V : GeometricBallTemporalCoulomb.Output G c j hBR u hT PR)
  (hpositiveL : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bL
    (GeometricPhysicalBallPath.connectionPath G c i hBL u t))
  (hpositiveR : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bR
    (GeometricPhysicalBallPath.connectionPath G c j hBR u t))
  (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ))
  (QL : NodeSource (U.node t)) (QR : NodeSource (V.node t))

include hpositiveL hpositiveR hrL hrR ht in
theorem source_point_agreement {x : M}
    (hxL : x∈(GeometricBallSmoothEquation.patch G c i hBL).region)
    (hxR : x∈(GeometricBallSmoothEquation.patch G c j hBR).region) :
    firstSourceDensity (p := CompactBundleCover.centers j) QR.image (chartAt Domain (CompactBundleCover.centers j) x)=
      firstSourceDensity (p := CompactBundleCover.centers i) QL.image (chartAt Domain (CompactBundleCover.centers i) x) ∧
    IntrinsicFourTensorEnergy.sourceDensity (p := CompactBundleCover.centers j) QR.image
        (chartAt Domain (CompactBundleCover.centers j) x)=
      IntrinsicFourTensorEnergy.sourceDensity (p := CompactBundleCover.centers i) QL.image
        (chartAt Domain (CompactBundleCover.centers i) x) := by
  have hL := (GeometricBallSmoothEquation.patch G c i hBL).mem_region_iff.mp hxL
  have hR := (GeometricBallSmoothEquation.patch G c j hBR).mem_region_iff.mp hxR
  have hpL : x∈(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).region :=
    (CompactBundleCover.patches i).mem_region_iff.mpr ⟨hL.1,hBL hL.2⟩
  have hpR : x∈(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) j).region :=
    (CompactBundleCover.patches j).mem_region_iff.mpr ⟨hR.1,hBR hR.2⟩
  obtain ⟨o,ho⟩ := BundleOverlapWindows.exists_window (CompactBundleCover.centers (rank := rank)
    (E := CocycleCanonicalFrames.Ambient G c)) CompactBundleCover.patches CompactBundleCover.frames
      CompactBundleCover.frame_domain i j hpL hpR
  have hy := (BundleOverlapRegion.patch o).mem_region_iff.mp ho
  let y := chartAt Domain o.center x
  have heL : o.leftChart y=chartAt Domain (CompactBundleCover.centers i) x := by
    rw [o.left_agrees (o.compact_left (o.patch_compact hy.2))]
    change chartAt Domain (CompactBundleCover.centers i) ((chartAt Domain o.center).symm (chartAt Domain o.center x))=_
    rw [(chartAt Domain o.center).left_inv hy.1]
  have heR : o.rightChart y=chartAt Domain (CompactBundleCover.centers j) x := by
    rw [o.right_agrees (o.compact_right (o.patch_compact hy.2))]
    change chartAt Domain (CompactBundleCover.centers j) ((chartAt Domain o.center).symm (chartAt Domain o.center x))=_
    rw [(chartAt Domain o.center).left_inv hy.1]
  let d := BundleOverlapBallRefinement.choose o y bL bR rL rR hy.2
    (heL.symm ▸ hL.2) (heR.symm ▸ hR.2)
  have h₁ := GeometricSmoothSourceScalarOverlap.actual_first_source_overlap G c o y d hBL hBR u U V
    hpositiveL hpositiveR hrL hrR t ht QL QR (mem_ball_self d.positive)
  have h₂ := GeometricSmoothSourceScalarOverlap.actual_second_source_overlap G c o y d hBL hBR u U V
    hpositiveL hpositiveR hrL hrR t ht QL QR (mem_ball_self d.positive)
  change firstSourceDensity (p := CompactBundleCover.centers j) QR.image (o.rightChart y)=
    firstSourceDensity (p := CompactBundleCover.centers i) QL.image (o.leftChart y) at h₁
  change IntrinsicFourTensorEnergy.sourceDensity (p := CompactBundleCover.centers j) QR.image (o.rightChart y)=
    IntrinsicFourTensorEnergy.sourceDensity (p := CompactBundleCover.centers i) QL.image (o.leftChart y) at h₂
  rw [heL,heR] at h₁ h₂
  exact ⟨h₁,h₂⟩
end PointAgreement

section Auxiliary
variable (δ : ℝ) (hδ : 0<δ) {T : ℝ} {z : Initial G c}
  (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)

abbrev Family := UniformParentCubicRealization.Family G c δ hδ u v

def flow : Bool → Model.StruweTemporalSolution (setting G c) z T
  | false => u
  | true => v

def orbit (k : Bool) (i : Index G c) :
    GeometricFiniteTemporalCutoffCover.SmoothOrbit G c (flow G c u v k) i := by
  cases k with
  | false => exact orbitU i
  | true => exact orbitV i

def output (k : Bool) (a : Family G c δ hδ u v) :
    GeometricBallTemporalCoulomb.Output G c a.1 (UniformParentCubicRealization.inside G c δ hδ u v a)
      (flow G c u v k) hT (UniformParentCubicRealization.outputs G c δ hδ u v hT orbitU orbitV a).initial := by
  cases k with
  | false => exact (UniformParentCubicRealization.outputs G c δ hδ u v hT orbitU orbitV a).left
  | true => exact (UniformParentCubicRealization.outputs G c δ hδ u v hT orbitU orbitV a).right

include orbitU orbitV in
theorem positive_orbit (k : Bool) (a : Family G c δ hδ u v) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G (UniformParentCubicRealization.center G c δ hδ u v a)
      (GeometricPhysicalBallPath.connectionPath G c a.1 (UniformParentCubicRealization.inside G c δ hδ u v a)
        (flow G c u v k) t) :=
  GeometricPhysicalBallSmoothOrbit.positive_representative G c a.1 (UniformParentCubicRealization.inside G c δ hδ u v a)
    (flow G c u v k) (orbit G c u v orbitU orbitV k a.1).gauge.value.val
    (orbit G c u v orbitU orbitV k a.1).gauge.derivative (orbit G c u v orbitU orbitV k a.1).gauge.weak_gradient
    (orbit G c u v orbitU orbitV k a.1).gauge.value.property (orbit G c u v orbitU orbitV k a.1).open_domain
    (orbit G c u v orbitU orbitV k a.1).compact_within (orbit G c u v orbitU orbitV k a.1).image
    (orbit G c u v orbitU orbitV k a.1).smooth (orbit G c u v orbitU orbitV k a.1).lie
    (orbit G c u v orbitU orbitV k a.1).equation t ht

def witness (k : Bool) (a : Family G c δ hδ u v) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    NodeSource ((output G c δ hδ u v hT orbitU orbitV k a).node t) :=
  let Q := UniformParentCubicRealization.source G c hT a.1 (UniformParentCubicRealization.inside G c δ hδ u v a)
    (flow G c u v k) (orbit G c u v orbitU orbitV k a.1) (output G c δ hδ u v hT orbitU orbitV k a) t ht
  ⟨UniformParentCubicRealization.sourceGauge G c a.1 (UniformParentCubicRealization.inside G c δ hδ u v a)
    (flow G c u v k) (orbit G c u v orbitU orbitV k a.1),Q.image,Q.smooth,Q.lie,Q.equation⟩

def localFirst (k : Bool) (a : Family G c δ hδ u v) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (x : M) : ℝ :=
  firstSourceDensity (p := CompactBundleCover.centers a.1)
    (witness G c δ hδ u v hT orbitU orbitV k a t ht).image (chartAt Domain (CompactBundleCover.centers a.1) x)

def localSecond (k : Bool) (a : Family G c δ hδ u v) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (x : M) : ℝ :=
  IntrinsicFourTensorEnergy.sourceDensity (p := CompactBundleCover.centers a.1)
    (witness G c δ hδ u v hT orbitU orbitV k a t ht).image (chartAt Domain (CompactBundleCover.centers a.1) x)

theorem local_agreement (k : Bool) (a a' : Family G c δ hδ u v) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ))
    {x : M} (hx : x∈UniformParentCubicRealization.domain G c δ hδ u v a)
    (hx' : x∈UniformParentCubicRealization.domain G c δ hδ u v a') :
    localFirst G c δ hδ u v hT orbitU orbitV k a' t ht x=localFirst G c δ hδ u v hT orbitU orbitV k a t ht x ∧
    localSecond G c δ hδ u v hT orbitU orbitV k a' t ht x=localSecond G c δ hδ u v hT orbitU orbitV k a t ht x :=
  source_point_agreement G c a.1 a'.1 (UniformParentCubicRealization.inside G c δ hδ u v a)
    (UniformParentCubicRealization.inside G c δ hδ u v a') (flow G c u v k)
    (output G c δ hδ u v hT orbitU orbitV k a) (output G c δ hδ u v hT orbitU orbitV k a')
    (positive_orbit G c δ hδ u v orbitU orbitV k a) (positive_orbit G c δ hδ u v orbitU orbitV k a')
    (UniformParentCubicRealization.positive G c δ hδ u v a) (UniformParentCubicRealization.positive G c δ hδ u v a')
    t ht (witness G c δ hδ u v hT orbitU orbitV k a t ht) (witness G c δ hδ u v hT orbitU orbitV k a' t ht) hx hx'

def index (x : M) : Family G c δ hδ u v := Classical.choose (UniformParentCubicRealization.covers G c δ hδ u v x)

theorem index_mem (x : M) : x∈UniformParentCubicRealization.domain G c δ hδ u v (index G c δ hδ u v x) :=
  Classical.choose_spec (UniformParentCubicRealization.covers G c δ hδ u v x)

def firstDensity (k : Bool) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (x : M) : ℝ :=
  localFirst G c δ hδ u v hT orbitU orbitV k (index G c δ hδ u v x) t ht x

def secondDensity (k : Bool) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (x : M) : ℝ :=
  localSecond G c δ hδ u v hT orbitU orbitV k (index G c δ hδ u v x) t ht x

theorem firstDensity_eq_local (k : Bool) (a : Family G c δ hδ u v) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ))
    {x : M} (hx : x∈UniformParentCubicRealization.domain G c δ hδ u v a) :
    firstDensity G c δ hδ u v hT orbitU orbitV k t ht x=localFirst G c δ hδ u v hT orbitU orbitV k a t ht x :=
  (local_agreement G c δ hδ u v hT orbitU orbitV k a (index G c δ hδ u v x) t ht hx (index_mem G c δ hδ u v x)).1

theorem secondDensity_eq_local (k : Bool) (a : Family G c δ hδ u v) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ))
    {x : M} (hx : x∈UniformParentCubicRealization.domain G c δ hδ u v a) :
    secondDensity G c δ hδ u v hT orbitU orbitV k t ht x=localSecond G c δ hδ u v hT orbitU orbitV k a t ht x :=
  (local_agreement G c δ hδ u v hT orbitU orbitV k a (index G c δ hδ u v x) t ht hx (index_mem G c δ hδ u v x)).2

theorem local_nonneg (k : Bool) (a : Family G c δ hδ u v) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ))
    {x : M} (hx : x∈UniformParentCubicRealization.domain G c δ hδ u v a) :
    0≤localFirst G c δ hδ u v hT orbitU orbitV k a t ht x ∧
      0≤localSecond G c δ hδ u v hT orbitU orbitV k a t ht x := by
  have hs := (GeometricBallSmoothEquation.patch G c a.1 (UniformParentCubicRealization.inside G c δ hδ u v a)).region_source hx
  exact source_density_nonneg (CompactBundleCover.centers a.1) (witness G c δ hδ u v hT orbitU orbitV k a t ht).image
    ((chartAt Domain (CompactBundleCover.centers a.1)).map_source hs)

theorem density_nonneg (k : Bool) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (x : M) :
    0≤firstDensity G c δ hδ u v hT orbitU orbitV k t ht x ∧
      0≤secondDensity G c δ hδ u v hT orbitU orbitV k t ht x :=
  local_nonneg G c δ hδ u v hT orbitU orbitV k (index G c δ hδ u v x) t ht (index_mem G c δ hδ u v x)

theorem first_coordinate_integrable (k : Bool) (a : Family G c δ hδ u v) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    Integrable (firstSourceDensity (p := CompactBundleCover.centers a.1)
      (witness G c δ hδ u v hT orbitU orbitV k a t ht).image)
      (RiemannianChartVolume.coordinateMeasure (CompactBundleCover.centers a.1)
        (ball (UniformParentCubicRealization.center G c δ hδ u v a) (UniformParentCubicRealization.radius G c δ hδ u v a))) := by
  have hi := IntrinsicThreeTensorEnergyTransport.actual_native_energy_integrable (CompactBundleCover.centers a.1)
    (output G c δ hδ u v hT orbitU orbitV k a) (positive_orbit G c δ hδ u v orbitU orbitV k a)
    (UniformParentCubicRealization.positive G c δ hδ u v a) (CompactBundleCover.patches a.1)
    (UniformParentCubicRealization.inside G c δ hδ u v a) (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩)
  have he := GeometricSmoothSourceScalarOverlap.nativeFirst_source_ae (CompactBundleCover.centers a.1)
    (output G c δ hδ u v hT orbitU orbitV k a) (positive_orbit G c δ hδ u v orbitU orbitV k a)
    (UniformParentCubicRealization.positive G c δ hδ u v a) (CompactBundleCover.patches a.1)
    (UniformParentCubicRealization.inside G c δ hδ u v a) t ht (witness G c δ hδ u v hT orbitU orbitV k a t ht)
  exact hi.congr ((withDensity_absolutelyContinuous _ _).ae_eq he)

theorem second_coordinate_integrable (k : Bool) (a : Family G c δ hδ u v) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    Integrable (IntrinsicFourTensorEnergy.sourceDensity (p := CompactBundleCover.centers a.1)
      (witness G c δ hδ u v hT orbitU orbitV k a t ht).image)
      (RiemannianChartVolume.coordinateMeasure (CompactBundleCover.centers a.1)
        (ball (UniformParentCubicRealization.center G c δ hδ u v a) (UniformParentCubicRealization.radius G c δ hδ u v a))) :=
  IntrinsicFourTensorEnergy.source_coordinate_integrable (CompactBundleCover.patches a.1)
    (UniformParentCubicRealization.inside G c δ hδ u v a) ((output G c δ hδ u v hT orbitU orbitV k a).node t)
    (witness G c δ hδ u v hT orbitU orbitV k a t ht).gauge (witness G c δ hδ u v hT orbitU orbitV k a t ht).image
    (witness G c δ hδ u v hT orbitU orbitV k a t ht).smooth (witness G c δ hδ u v hT orbitU orbitV k a t ht).equation
    (UniformParentCubicRealization.positive G c δ hδ u v a)

theorem first_patch_integral (k : Bool) (a : Family G c δ hδ u v) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    IntegrableOn (firstDensity G c δ hδ u v hT orbitU orbitV k t ht) (UniformParentCubicRealization.domain G c δ hδ u v a)
      RiemannianVolume.volume ∧
    (∫ x in UniformParentCubicRealization.domain G c δ hδ u v a,firstDensity G c δ hδ u v hT orbitU orbitV k t ht x
      ∂RiemannianVolume.volume)=∫ y,firstSourceDensity (p := CompactBundleCover.centers a.1)
        (witness G c δ hδ u v hT orbitU orbitV k a t ht).image y
      ∂RiemannianChartVolume.coordinateMeasure (CompactBundleCover.centers a.1)
        (ball (UniformParentCubicRealization.center G c δ hδ u v a) (UniformParentCubicRealization.radius G c δ hδ u v a)) := by
  apply RiemannianPatchIntegral.realization
    (GeometricBallSmoothEquation.patch G c a.1 (UniformParentCubicRealization.inside G c δ hδ u v a))
    _ _ (first_coordinate_integrable G c δ hδ u v hT orbitU orbitV k a t ht)
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  have hx : (chartAt Domain (CompactBundleCover.centers a.1)).symm y∈UniformParentCubicRealization.domain G c δ hδ u v a :=
    ⟨y,hy,rfl⟩
  rw [firstDensity_eq_local G c δ hδ u v hT orbitU orbitV k a t ht hx]
  change firstSourceDensity _ (chartAt Domain (CompactBundleCover.centers a.1) ((chartAt Domain (CompactBundleCover.centers a.1)).symm y))=_
  rw [(chartAt Domain (CompactBundleCover.centers a.1)).right_inv
    ((CompactBundleCover.patches a.1).patch_target (UniformParentCubicRealization.inside G c δ hδ u v a hy))]

theorem second_patch_integral (k : Bool) (a : Family G c δ hδ u v) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    IntegrableOn (secondDensity G c δ hδ u v hT orbitU orbitV k t ht) (UniformParentCubicRealization.domain G c δ hδ u v a)
      RiemannianVolume.volume ∧
    (∫ x in UniformParentCubicRealization.domain G c δ hδ u v a,secondDensity G c δ hδ u v hT orbitU orbitV k t ht x
      ∂RiemannianVolume.volume)=∫ y,IntrinsicFourTensorEnergy.sourceDensity (p := CompactBundleCover.centers a.1)
        (witness G c δ hδ u v hT orbitU orbitV k a t ht).image y
      ∂RiemannianChartVolume.coordinateMeasure (CompactBundleCover.centers a.1)
        (ball (UniformParentCubicRealization.center G c δ hδ u v a) (UniformParentCubicRealization.radius G c δ hδ u v a)) := by
  apply RiemannianPatchIntegral.realization
    (GeometricBallSmoothEquation.patch G c a.1 (UniformParentCubicRealization.inside G c δ hδ u v a))
    _ _ (second_coordinate_integrable G c δ hδ u v hT orbitU orbitV k a t ht)
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  have hx : (chartAt Domain (CompactBundleCover.centers a.1)).symm y∈UniformParentCubicRealization.domain G c δ hδ u v a :=
    ⟨y,hy,rfl⟩
  rw [secondDensity_eq_local G c δ hδ u v hT orbitU orbitV k a t ht hx]
  change IntrinsicFourTensorEnergy.sourceDensity _ (chartAt Domain (CompactBundleCover.centers a.1)
    ((chartAt Domain (CompactBundleCover.centers a.1)).symm y))=_
  rw [(chartAt Domain (CompactBundleCover.centers a.1)).right_inv
    ((CompactBundleCover.patches a.1).patch_target (UniformParentCubicRealization.inside G c δ hδ u v a hy))]

theorem first_integrable (k : Bool) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    Integrable (firstDensity G c δ hδ u v hT orbitU orbitV k t ht) RiemannianVolume.volume :=
  FiniteCoverIntegral.integrable RiemannianVolume.volume (UniformParentCubicRealization.domain G c δ hδ u v)
    (UniformParentCubicRealization.covers G c δ hδ u v) _
    (fun a => (first_patch_integral G c δ hδ u v hT orbitU orbitV k a t ht).1)

theorem second_integrable (k : Bool) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    Integrable (secondDensity G c δ hδ u v hT orbitU orbitV k t ht) RiemannianVolume.volume :=
  FiniteCoverIntegral.integrable RiemannianVolume.volume (UniformParentCubicRealization.domain G c δ hδ u v)
    (UniformParentCubicRealization.covers G c δ hδ u v) _
    (fun a => (second_patch_integral G c δ hδ u v hT orbitU orbitV k a t ht).1)

def firstEnergy (k : Bool) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) : ℝ :=
  ∫ x,firstDensity G c δ hδ u v hT orbitU orbitV k t ht x ∂RiemannianVolume.volume

def secondEnergy (k : Bool) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) : ℝ :=
  ∫ x,secondDensity G c δ hδ u v hT orbitU orbitV k t ht x ∂RiemannianVolume.volume

theorem energy_nonneg (k : Bool) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    0≤firstEnergy G c δ hδ u v hT orbitU orbitV k t ht ∧ 0≤secondEnergy G c δ hδ u v hT orbitU orbitV k t ht :=
  ⟨integral_nonneg (fun x => (density_nonneg G c δ hδ u v hT orbitU orbitV k t ht x).1),
    integral_nonneg (fun x => (density_nonneg G c δ hδ u v hT orbitU orbitV k t ht x).2)⟩

def localFirstEnergy (k : Bool) (a : Family G c δ hδ u v) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) : ℝ :=
  ∫ y,firstSourceDensity (p := CompactBundleCover.centers a.1)
    (witness G c δ hδ u v hT orbitU orbitV k a t ht).image y
    ∂RiemannianChartVolume.coordinateMeasure (CompactBundleCover.centers a.1)
      (ball (UniformParentCubicRealization.center G c δ hδ u v a) (UniformParentCubicRealization.radius G c δ hδ u v a))

def localSecondEnergy (k : Bool) (a : Family G c δ hδ u v) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) : ℝ :=
  ∫ y,IntrinsicFourTensorEnergy.sourceDensity (p := CompactBundleCover.centers a.1)
    (witness G c δ hδ u v hT orbitU orbitV k a t ht).image y
    ∂RiemannianChartVolume.coordinateMeasure (CompactBundleCover.centers a.1)
      (ball (UniformParentCubicRealization.center G c δ hδ u v a) (UniformParentCubicRealization.radius G c δ hδ u v a))

theorem first_cover_bounds (k : Bool) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    firstEnergy G c δ hδ u v hT orbitU orbitV k t ht≤
      ∑ a : Family G c δ hδ u v,localFirstEnergy G c δ hδ u v hT orbitU orbitV k a t ht ∧
    (∑ a : Family G c δ hδ u v,localFirstEnergy G c δ hδ u v hT orbitU orbitV k a t ht)≤
      (UniformParentCurvatureNet.multiplicityBound G c : ℝ)*firstEnergy G c δ hδ u v hT orbitU orbitV k t ht := by
  have hmeas (a : Family G c δ hδ u v) : MeasurableSet (UniformParentCubicRealization.domain G c δ hδ u v a) :=
    (GeometricBallSmoothEquation.patch G c a.1 (UniformParentCubicRealization.inside G c δ hδ u v a)).region_open.measurableSet
  have hlocal := fun a : Family G c δ hδ u v => (first_patch_integral G c δ hδ u v hT orbitU orbitV k a t ht).1
  have hpos := fun x : M => (density_nonneg G c δ hδ u v hT orbitU orbitV k t ht x).1
  have hl := (FiniteCoverIntegral.bounds RiemannianVolume.volume (UniformParentCubicRealization.domain G c δ hδ u v)
    hmeas (UniformParentCubicRealization.covers G c δ hδ u v) _ hlocal hpos).1
  have hu := Multiplicity.upper RiemannianVolume.volume (UniformParentCubicRealization.domain G c δ hδ u v) hmeas
    _ (first_integrable G c δ hδ u v hT orbitU orbitV k t ht) hlocal hpos
    (UniformParentCurvatureNet.multiplicityBound G c) (UniformParentCubicRealization.point_multiplicity G c δ hδ u v)
  have he : (∑ a : Family G c δ hδ u v,∫ x in UniformParentCubicRealization.domain G c δ hδ u v a,
      firstDensity G c δ hδ u v hT orbitU orbitV k t ht x ∂RiemannianVolume.volume)=
      ∑ a : Family G c δ hδ u v,localFirstEnergy G c δ hδ u v hT orbitU orbitV k a t ht :=
    Finset.sum_congr rfl (fun a _ => (first_patch_integral G c δ hδ u v hT orbitU orbitV k a t ht).2)
  rw [he] at hl hu
  exact ⟨hl,hu⟩

theorem second_cover_bounds (k : Bool) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    secondEnergy G c δ hδ u v hT orbitU orbitV k t ht≤
      ∑ a : Family G c δ hδ u v,localSecondEnergy G c δ hδ u v hT orbitU orbitV k a t ht ∧
    (∑ a : Family G c δ hδ u v,localSecondEnergy G c δ hδ u v hT orbitU orbitV k a t ht)≤
      (UniformParentCurvatureNet.multiplicityBound G c : ℝ)*secondEnergy G c δ hδ u v hT orbitU orbitV k t ht := by
  have hmeas (a : Family G c δ hδ u v) : MeasurableSet (UniformParentCubicRealization.domain G c δ hδ u v a) :=
    (GeometricBallSmoothEquation.patch G c a.1 (UniformParentCubicRealization.inside G c δ hδ u v a)).region_open.measurableSet
  have hlocal := fun a : Family G c δ hδ u v => (second_patch_integral G c δ hδ u v hT orbitU orbitV k a t ht).1
  have hpos := fun x : M => (density_nonneg G c δ hδ u v hT orbitU orbitV k t ht x).2
  have hl := (FiniteCoverIntegral.bounds RiemannianVolume.volume (UniformParentCubicRealization.domain G c δ hδ u v)
    hmeas (UniformParentCubicRealization.covers G c δ hδ u v) _ hlocal hpos).1
  have hu := Multiplicity.upper RiemannianVolume.volume (UniformParentCubicRealization.domain G c δ hδ u v) hmeas
    _ (second_integrable G c δ hδ u v hT orbitU orbitV k t ht) hlocal hpos
    (UniformParentCurvatureNet.multiplicityBound G c) (UniformParentCubicRealization.point_multiplicity G c δ hδ u v)
  have he : (∑ a : Family G c δ hδ u v,∫ x in UniformParentCubicRealization.domain G c δ hδ u v a,
      secondDensity G c δ hδ u v hT orbitU orbitV k t ht x ∂RiemannianVolume.volume)=
      ∑ a : Family G c δ hδ u v,localSecondEnergy G c δ hδ u v hT orbitU orbitV k a t ht :=
    Finset.sum_congr rfl (fun a _ => (second_patch_integral G c δ hδ u v hT orbitU orbitV k a t ht).2)
  rw [he] at hl hu
  exact ⟨hl,hu⟩

end Auxiliary

end
end YangMillsUniqueness.Geometry.GeometricAuxiliaryIntrinsicScalarEnergy
