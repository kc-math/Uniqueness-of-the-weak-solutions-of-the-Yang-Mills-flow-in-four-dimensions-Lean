import YangMillsUniqueness.Geometry.GeometricCommonTemporalCoulomb
import YangMillsUniqueness.Geometry.GeometricPhysicalHodgeCutoffData
import YangMillsUniqueness.Geometry.ChartScalarTestExtension
import YangMillsUniqueness.Comparison.CoverLocalization

/-! Construct one finite actual output/datum/energy-cutoff family from
the explicit fixed smooth-orbit source data. The plateau cover follows
from compactness AFTER all local analytic choices have been made. -/
namespace YangMillsUniqueness.Geometry.GeometricFiniteTemporalCutoffCover
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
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

structure SmoothOrbit (w : Model.StruweTemporalSolution (setting G c) z T) (i : Index G c) where
  gauge : ChartSobolevGauge.OnDomain G (CompactBundleCover.patches i).U
  smoothDomain : Set Domain
  open_domain : IsOpen smoothDomain
  compact_within : (CompactBundleCover.patches i).K⊆smoothDomain
  image : ℝ → MatrixConnection rank
  smooth : ∀ t∈Ioc 0 T,∀ a,ContDiffOn ℝ (⊤ : ℕ∞) (fun x => image t x a) smoothDomain
  lie : ∀ t∈Ioc 0 T,∀ x∈smoothDomain,∀ a,image t x a∈G.lie
  equation : ∀ t∈Ioc 0 T,
    MetricRoughGaugeLocalEquation.localConnection G c i gauge.value.val gauge.derivative gauge.value.property
      ((setting G c).coefficient (w.connection t)) =ᵐ[domainMeasure (CompactBundleCover.patches i).U]
        SmoothConnectionGauge.valueField (image t)

variable (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (cap : Index G c → ℝ)

structure Ball (q : M) where
  index : Index G c
  source_mem : q∈(CompactBundleCover.patches index).region
  radius : ℝ
  positive : 0<radius
  radius_lt_one : radius<1
  inside : Metric.ball (chartAt Domain (CompactBundleCover.centers index) q) radius⊆(CompactBundleCover.patches index).U

structure Pair {q : M} (B : Ball G c q) where
  initial : DiscreteRelativeGenerator.Node G (chartAt Domain (CompactBundleCover.centers B.index) q) B.radius
  left : GeometricBallTemporalCoulomb.Output G c B.index B.inside u hT initial
  right : GeometricBallTemporalCoulomb.Output G c B.index B.inside v hT initial

structure PointData (q : M) where
  ball : Ball G c q
  pair : Pair G c u v hT ball
  small_left : ∀ t : Icc (0 : ℝ) T,‖GeometricPhysicalBallPath.curvaturePath G c ball.index ball.inside u t‖<cap ball.index
  small_right : ∀ t : Icc (0 : ℝ) T,‖GeometricPhysicalBallPath.curvaturePath G c ball.index ball.inside v t‖<cap ball.index
  datum : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers ball.index) q
    (chartAt Domain (CompactBundleCover.centers ball.index) q) ball.radius

variable {u v hT cap}

namespace PointData
variable {q : M} (D : PointData G c u v hT cap q)

def sourcePatch : IntrinsicMetricPatch.Patch (CompactBundleCover.centers D.ball.index) :=
  GeometricBallSmoothEquation.patch G c D.ball.index D.ball.inside
def domain : Set M := (sourcePatch G c D).region

def cutoff : ContDiffBump (chartAt Domain (CompactBundleCover.centers D.ball.index) q) :=
  GeometricPhysicalHodgeCutoffData.energyCutoff G c D.ball.index D.ball.inside u v D.pair.left D.pair.right D.datum

def value : M → ℝ := ChartScalarTestExtension.pullback (CompactBundleCover.centers D.ball.index) (cutoff G c D)

theorem support_ball : tsupport (cutoff G c D)⊆
    Metric.ball (chartAt Domain (CompactBundleCover.centers D.ball.index) q) D.ball.radius :=
  GeometricCommonPhysicalCurvatureCutoff.support_ball G c D.ball.index D.ball.inside u v D.pair.left D.pair.right
    (GeometricPhysicalHodgeCutoffData.datum G c D.ball.index D.ball.inside u v D.pair.left D.pair.right D.datum)

theorem support_target : tsupport (cutoff G c D)⊆(chartAt Domain (CompactBundleCover.centers D.ball.index)).target :=
  (support_ball G c D).trans (D.ball.inside.trans (CompactBundleCover.patches D.ball.index).patch_target)

theorem smooth_value : ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (value G c D) :=
  ChartScalarTestExtension.smooth _ (cutoff G c D) (cutoff G c D).contDiff
    (cutoff G c D).hasCompactSupport (support_target G c D)

theorem compact_value : HasCompactSupport (value G c D) :=
  ChartScalarTestExtension.compact_support _ (cutoff G c D) (cutoff G c D).hasCompactSupport (support_target G c D)

theorem value_nonneg (x : M) : 0≤value G c D x := by
  classical
  by_cases hx : x∈(chartAt Domain (CompactBundleCover.centers D.ball.index)).source
  · rw [value,ChartScalarTestExtension.pullback_of_mem _ _ hx]
    exact (cutoff G c D).nonneg
  · simp only [value,ChartScalarTestExtension.pullback,indicator_of_notMem hx,le_refl]

theorem value_le_one (x : M) : value G c D x≤1 := by
  classical
  by_cases hx : x∈(chartAt Domain (CompactBundleCover.centers D.ball.index)).source
  · rw [value,ChartScalarTestExtension.pullback_of_mem _ _ hx]
    exact (cutoff G c D).le_one
  · simp only [value,ChartScalarTestExtension.pullback,indicator_of_notMem hx]
    norm_num

theorem vanishes {x : M} (hx : x∉domain G c D) : value G c D x=0 := by
  classical
  by_cases hs : x∈(chartAt Domain (CompactBundleCover.centers D.ball.index)).source
  · rw [value,ChartScalarTestExtension.pullback_of_mem _ _ hs]
    apply image_eq_zero_of_notMem_tsupport
    intro hc
    exact hx ((sourcePatch G c D).mem_region_iff.mpr ⟨hs,support_ball G c D hc⟩)
  · simp only [value,ChartScalarTestExtension.pullback,indicator_of_notMem hs]

def plateau : Set M := interior {x | value G c D x=1}

theorem plateau_open : IsOpen (plateau G c D) := isOpen_interior

theorem plateau_one {x : M} (hx : x∈plateau G c D) : value G c D x=1 := by
  have hsub : interior {x : M | value G c D x=1}⊆{x : M | value G c D x=1} := interior_subset
  exact hsub hx

theorem center_mem_plateau : q∈plateau G c D := by
  have hq := ((CompactBundleCover.patches D.ball.index).mem_region_iff.mp D.ball.source_mem).1
  have hloc : ∀ᶠ x in 𝓝 q,value G c D x=1 := by
    filter_upwards [(chartAt Domain (CompactBundleCover.centers D.ball.index)).open_source.mem_nhds hq,
      (cutoff G c D).eventuallyEq_one.comp_tendsto
        ((chartAt Domain (CompactBundleCover.centers D.ball.index)).continuousAt hq)] with x hx ho
    exact (ChartScalarTestExtension.pullback_of_mem _ _ hx).trans ho
  exact mem_interior_iff_mem_nhds.mpr hloc

theorem plateau_subset : plateau G c D⊆domain G c D := by
  intro x hx
  by_contra hn
  have hzero := vanishes G c D hn
  have hone := plateau_one G c D hx
  exact zero_ne_one (hzero.symm.trans hone)

end PointData

variable (u v hT cap)
  (hcap : ∀ i,0<cap i)
  (orbitU : ∀ i,SmoothOrbit G c u i) (orbitV : ∀ i,SmoothOrbit G c v i)

include hcap orbitU orbitV in
theorem nonempty_point (q : M) : Nonempty (PointData G c u v hT cap q) := by
  obtain ⟨i,hi⟩ := CompactBundleCover.covers (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) q
  have hq := (CompactBundleCover.patches i).mem_region_iff.mp hi
  let ε := min (UniformSmoothCoulombBall.epsilon rank) (cap i)
  have hε : 0<ε := lt_min (UniformSmoothCoulombBall.epsilon_pos rank) (hcap i)
  obtain ⟨r,hr,hBU,hr1,hsmallU,hsmallV⟩ :=
    GeometricPairedBallSmallness.exists_radius G c i u v hq.2 hε hε (by norm_num : (0 : ℝ)<1)
  have hu : ∀ t : Icc (0 : ℝ) T,‖GeometricPhysicalBallPath.curvaturePath G c i hBU u t‖<
      UniformSmoothCoulombBall.epsilon rank := fun t => (hsmallU t).trans_le (min_le_left _ _)
  have hv : ∀ t : Icc (0 : ℝ) T,‖GeometricPhysicalBallPath.curvaturePath G c i hBU v t‖<
      UniformSmoothCoulombBall.epsilon rank := fun t => (hsmallV t).trans_le (min_le_left _ _)
  obtain ⟨P,hP,hF,hPs,⟨U⟩⟩ := GeometricBallTemporalCoulomb.exists_initial_output G c i hr hBU u
    (orbitU i).gauge.value.val (orbitU i).gauge.derivative (orbitU i).gauge.weak_gradient (orbitU i).gauge.value.property
    (orbitU i).open_domain (orbitU i).compact_within (orbitU i).image (orbitU i).smooth (orbitU i).lie
    (orbitU i).equation hu hT
  have hA0 := GeometricPairedBallSmallness.initial_connection_eq G c i u v hT.le hBU
  have hF0 := GeometricPairedBallSmallness.initial_curvature_eq G c i u v hT.le hBU
  have hPv : P.physical=GeometricPhysicalBallPath.connectionPath G c i hBU v ⟨0,le_rfl,hT.le⟩ := hP.trans hA0
  have hFv : P.connection.curvature=TensorCurvatureTransfer.conjugate P.gauge.val
      (GeometricPhysicalBallPath.curvaturePath G c i hBU v ⟨0,le_rfl,hT.le⟩) P.orthogonal.property := by
    rw [←hF0]
    exact hF
  obtain ⟨V⟩ := GeometricBallTemporalCoulomb.nonempty_with_initial G c i hr hBU v
    (orbitV i).gauge.value.val (orbitV i).gauge.derivative (orbitV i).gauge.weak_gradient (orbitV i).gauge.value.property
    (orbitV i).open_domain (orbitV i).compact_within (orbitV i).image (orbitV i).smooth (orbitV i).lie
    (orbitV i).equation hv hT P hPv hFv hPs
  let d := Classical.choice (NormalizedChartTransitionWindow.nonempty_data
    (CompactBundleCover.centers i) q hq.1 (mem_ball_self hr))
  let B : Ball G c q := ⟨i,hi,r,hr,hr1,hBU⟩
  let UV : Pair G c u v hT B := ⟨P,U,V⟩
  exact ⟨⟨B,UV,fun t => (hsmallU t).trans_le (min_le_right _ _),
    fun t => (hsmallV t).trans_le (min_le_right _ _),d⟩⟩

def point (q : M) : PointData G c u v hT cap q :=
  Classical.choice (nonempty_point G c u v hT cap hcap orbitU orbitV q)

theorem exists_finite_plateau_cover : ∃ F : Finset M,∀ x : M,∃ q : F,
    x∈PointData.plateau G c (point G c u v hT cap hcap orbitU orbitV q) := by
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover
    (fun q : M => PointData.plateau G c (point G c u v hT cap hcap orbitU orbitV q))
    (fun q => PointData.plateau_open G c _)
    (show univ⊆⋃ q : M,PointData.plateau G c (point G c u v hT cap hcap orbitU orbitV q) from
      fun q _ => mem_iUnion.mpr ⟨q,PointData.center_mem_plateau G c _⟩)
  refine ⟨F,fun x => ?_⟩
  obtain ⟨q,hq,hx⟩ := mem_iUnion₂.mp (hF (mem_univ x))
  exact ⟨⟨q,hq⟩,hx⟩

def indices : Finset M := Classical.choose (exists_finite_plateau_cover G c u v hT cap hcap orbitU orbitV)

def selected (q : indices G c u v hT cap hcap orbitU orbitV) : PointData G c u v hT cap q.val :=
  point G c u v hT cap hcap orbitU orbitV q.val

theorem covers (x : M) : ∃ q : indices G c u v hT cap hcap orbitU orbitV,
    x∈PointData.plateau G c (selected G c u v hT cap hcap orbitU orbitV q) :=
  Classical.choose_spec (exists_finite_plateau_cover G c u v hT cap hcap orbitU orbitV) x

def cover : Comparison.CutoffCover (indices G c u v hT cap hcap orbitU orbitV) M where
  domain q := PointData.domain G c (selected G c u v hT cap hcap orbitU orbitV q)
  cutoff q := PointData.value G c (selected G c u v hT cap hcap orbitU orbitV q)
  nonneg q := PointData.value_nonneg G c _
  le_one q := PointData.value_le_one G c _
  vanishes q _ hx := PointData.vanishes G c _ hx
  plateau x _hx := by
    obtain ⟨q,hq⟩ := covers G c u v hT cap hcap orbitU orbitV x
    exact ⟨q,PointData.plateau_one G c _ hq⟩

theorem cover_domain (x : M) : ∃ q : indices G c u v hT cap hcap orbitU orbitV,
    x∈(cover G c u v hT cap hcap orbitU orbitV).domain q := by
  obtain ⟨q,hq⟩ := covers G c u v hT cap hcap orbitU orbitV x
  exact ⟨q,PointData.plateau_subset G c _ hq⟩


theorem cover_cutoff_inverse (a : indices G c u v hT cap hcap orbitU orbitV)
    {y : Domain} (hy : y∈Metric.ball
      (chartAt Domain (CompactBundleCover.centers (selected G c u v hT cap hcap orbitU orbitV a).ball.index) a.val)
      (selected G c u v hT cap hcap orbitU orbitV a).ball.radius) :
    (cover G c u v hT cap hcap orbitU orbitV).cutoff a
      ((chartAt Domain (CompactBundleCover.centers (selected G c u v hT cap hcap orbitU orbitV a).ball.index)).symm y)=
        PointData.cutoff G c (selected G c u v hT cap hcap orbitU orbitV a) y :=
  ChartScalarTestExtension.pullback_inverse _ _
    ((CompactBundleCover.patches (selected G c u v hT cap hcap orbitU orbitV a).ball.index).patch_target
      ((selected G c u v hT cap hcap orbitU orbitV a).ball.inside hy))

theorem sum_weights (x : M) :
    ∑ a : indices G c u v hT cap hcap orbitU orbitV,(cover G c u v hT cap hcap orbitU orbitV).weight a x=1 :=
  (cover G c u v hT cap hcap orbitU orbitV).sum_weight x
    (cover_domain G c u v hT cap hcap orbitU orbitV x)


end
end YangMillsUniqueness.Geometry.GeometricFiniteTemporalCutoffCover
