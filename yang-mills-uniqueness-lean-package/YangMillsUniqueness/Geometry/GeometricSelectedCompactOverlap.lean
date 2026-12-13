import YangMillsUniqueness.Geometry.GeometricChartCriticalTimeIntegrable
import YangMillsUniqueness.Geometry.BundleOverlapBallRefinement

/-! Actual principal overlap balls for the SAME selected PointData.
Only compact supported/working regions are finitely covered. No estimate
or compatibility contract, or full open-ball overlap cover, is assumed. -/
namespace YangMillsUniqueness.Geometry.GeometricSelectedCompactOverlap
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
  (cap : Index G c → ℝ) (hcap : ∀ i,0<cap i)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
local notation "J" => GeometricFiniteTemporalCutoffCover.indices G c u v hT cap hcap orbitU orbitV
local notation "D" => GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV
local notation "parents" => CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)

def sourceRegion (a : J) : Set M := GeometricFiniteTemporalCutoffCover.PointData.domain G c (D a)
def cutoffSupport (a : J) : Set M := tsupport (GeometricFiniteTemporalCutoffCover.PointData.value G c (D a))

theorem cutoffSupport_compact (a : J) : IsCompact (cutoffSupport G c u v hT cap hcap orbitU orbitV a) :=
  GeometricFiniteTemporalCutoffCover.PointData.compact_value G c (D a)

theorem cutoffSupport_inside (a : J) : cutoffSupport G c u v hT cap hcap orbitU orbitV a⊆
    sourceRegion G c u v hT cap hcap orbitU orbitV a := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := ChartScalarTestExtension.tsupport_subset (centers (D a).ball.index)
    (GeometricFiniteTemporalCutoffCover.PointData.cutoff G c (D a))
    (GeometricFiniteTemporalCutoffCover.PointData.cutoff G c (D a)).hasCompactSupport
    (GeometricFiniteTemporalCutoffCover.PointData.support_target G c (D a)) hx
  exact ⟨y,GeometricFiniteTemporalCutoffCover.PointData.support_ball G c (D a) hy,rfl⟩

theorem source_mem_parent (a : J) {x : M}
    (hx : x∈sourceRegion G c u v hT cap hcap orbitU orbitV a) : x∈(parents (D a).ball.index).region := by
  have h := (GeometricFiniteTemporalCutoffCover.PointData.sourcePatch G c (D a)).mem_region_iff.mp hx
  exact (parents (D a).ball.index).mem_region_iff.mpr ⟨h.1,(D a).ball.inside h.2⟩

theorem source_coordinates (a : J) {x : M}
    (hx : x∈sourceRegion G c u v hT cap hcap orbitU orbitV a) :
    chartAt Domain (centers (D a).ball.index) x∈
      ball (chartAt Domain (centers (D a).ball.index) a.val) (D a).ball.radius :=
  ((GeometricFiniteTemporalCutoffCover.PointData.sourcePatch G c (D a)).mem_region_iff.mp hx).2

/-- All fields are actual geometric data, not analytic comparisons. -/
structure Local (a b : J) (x : M) where
  overlap : GeometricTemporalCurvatureOverlap.Overlap G c (D a).ball.index (D b).ball.index
  refinement : BundleOverlapBallRefinement.Data overlap (chartAt Domain overlap.center x)
    (chartAt Domain (centers (D a).ball.index) a.val)
    (chartAt Domain (centers (D b).ball.index) b.val) (D a).ball.radius (D b).ball.radius
  contains : x∈BundleOverlapRegion.region (BundleOverlapBallRefinement.window overlap
    (chartAt Domain overlap.center x) (chartAt Domain (centers (D a).ball.index) a.val)
    (chartAt Domain (centers (D b).ball.index) b.val) (D a).ball.radius (D b).ball.radius refinement)

theorem nonempty_local (a b : J) {x : M}
    (ha : x∈sourceRegion G c u v hT cap hcap orbitU orbitV a)
    (hb : x∈sourceRegion G c u v hT cap hcap orbitU orbitV b) :
    Nonempty (Local G c u v hT cap hcap orbitU orbitV a b x) := by
  obtain ⟨o,ho⟩ := BundleOverlapWindows.exists_window centers parents frames
    (CompactBundleCover.frame_domain (rank := rank) (E := CocycleCanonicalFrames.Ambient G c))
    (D a).ball.index (D b).ball.index
    (source_mem_parent G c u v hT cap hcap orbitU orbitV a ha)
    (source_mem_parent G c u v hT cap hcap orbitU orbitV b hb)
  let y := chartAt Domain o.center x
  have hp := (BundleOverlapRegion.patch o).mem_region_iff.mp ho
  have hy : y∈o.U := hp.2
  have hl : o.leftChart y=chartAt Domain (centers (D a).ball.index) x := by
    rw [o.left_agrees (o.compact_left (o.patch_compact hy))]
    change chartAt Domain (centers (D a).ball.index) ((chartAt Domain o.center).symm y)=_
    rw [(chartAt Domain o.center).left_inv hp.1]
  have hr : o.rightChart y=chartAt Domain (centers (D b).ball.index) x := by
    rw [o.right_agrees (o.compact_right (o.patch_compact hy))]
    change chartAt Domain (centers (D b).ball.index) ((chartAt Domain o.center).symm y)=_
    rw [(chartAt Domain o.center).left_inv hp.1]
  have hL : o.leftChart y∈ball (chartAt Domain (centers (D a).ball.index) a.val) (D a).ball.radius := by
    rw [hl]
    exact source_coordinates G c u v hT cap hcap orbitU orbitV a ha
  have hR : o.rightChart y∈ball (chartAt Domain (centers (D b).ball.index) b.val) (D b).ball.radius := by
    rw [hr]
    exact source_coordinates G c u v hT cap hcap orbitU orbitV b hb
  let d := BundleOverlapBallRefinement.choose o y
    (chartAt Domain (centers (D a).ball.index) a.val)
    (chartAt Domain (centers (D b).ball.index) b.val) (D a).ball.radius (D b).ball.radius hy hL hR
  refine ⟨⟨o,d,?_⟩⟩
  apply (BundleOverlapRegion.patch (BundleOverlapBallRefinement.window o y
    (chartAt Domain (centers (D a).ball.index) a.val)
    (chartAt Domain (centers (D b).ball.index) b.val) (D a).ball.radius (D b).ball.radius d)).mem_region_iff.mpr
  exact ⟨hp.1,mem_ball_self d.positive⟩

namespace Local
variable {G c u v hT cap hcap orbitU orbitV}

def window {a b : J} {x : M} (L : Local G c u v hT cap hcap orbitU orbitV a b x) :
    GeometricTemporalCurvatureOverlap.Overlap G c (D a).ball.index (D b).ball.index :=
  BundleOverlapBallRefinement.window L.overlap (chartAt Domain L.overlap.center x)
    (chartAt Domain (centers (D a).ball.index) a.val)
    (chartAt Domain (centers (D b).ball.index) b.val) (D a).ball.radius (D b).ball.radius L.refinement

def region {a b : J} {x : M} (L : Local G c u v hT cap hcap orbitU orbitV a b x) : Set M :=
  BundleOverlapRegion.region L.window

theorem region_open {a b : J} {x : M} (L : Local G c u v hT cap hcap orbitU orbitV a b x) :
    IsOpen L.region := BundleOverlapRegion.region_open L.window

theorem mem_region {a b : J} {x : M} (L : Local G c u v hT cap hcap orbitU orbitV a b x) :
    x∈L.region := L.contains

theorem window_domain {a b : J} {x : M} (L : Local G c u v hT cap hcap orbitU orbitV a b x) :
    L.window.U=ball (chartAt Domain L.overlap.center x) L.refinement.radius := rfl

theorem left_image {a b : J} {x : M} (L : Local G c u v hT cap hcap orbitU orbitV a b x) :
    L.window.leftWindow.image⊆
      ball (chartAt Domain (centers (D a).ball.index) a.val) (D a).ball.radius :=
  BundleOverlapBallRefinement.left_image _ _ _ _ _ _ L.refinement

theorem right_image {a b : J} {x : M} (L : Local G c u v hT cap hcap orbitU orbitV a b x) :
    L.window.rightWindow.image⊆
      ball (chartAt Domain (centers (D b).ball.index) b.val) (D b).ball.radius :=
  BundleOverlapBallRefinement.right_image _ _ _ _ _ _ L.refinement

theorem principalTransition_eq {a b : J} {x : M}
    (L : Local G c u v hT cap hcap orbitU orbitV a b x) (y : Domain) :
    GeometricTemporalCurvatureOverlap.principalTransition G c L.window y=
      (CocycleCanonicalFrames.frameData G c).transition (D b).ball.index (D a).ball.index
        ((chartAt Domain L.overlap.center).symm y) := rfl

end Local

/-- The larger closed common working image, still STRICTLY inside the
same physical source ball. It is not the closure of the physical ball. -/
def workingDatum (a : J) :=
  ConstructedCommonHodgeWindow.window (D a).pair.left (D a).pair.right (D a).datum (1/64 : ℝ)

def workingSet (a : J) : Set M :=
  (fun y => (chartAt Domain (centers (D a).ball.index)).symm
    ((NormalizedChartTransitionWindow.window (D a).datum).chart y)) ''
      closedBall (0 : Domain) (workingDatum G c u v hT cap hcap orbitU orbitV a).radius

theorem working_chart_inside (a : J) {y : Domain}
    (hy : y∈closedBall (0 : Domain) (workingDatum G c u v hT cap hcap orbitU orbitV a).radius) :
    (NormalizedChartTransitionWindow.window (D a).datum).chart y∈
      ball (chartAt Domain (centers (D a).ball.index) a.val) (D a).ball.radius :=
  (D a).datum.image ⟨y,closedBall_subset_ball
    (ConstructedCommonHodgeWindow.radius_lt (D a).pair.left (D a).pair.right (D a).datum (1/64 : ℝ)) hy,rfl⟩

theorem workingSet_inside (a : J) : workingSet G c u v hT cap hcap orbitU orbitV a⊆
    sourceRegion G c u v hT cap hcap orbitU orbitV a := by
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨_,working_chart_inside G c u v hT cap hcap orbitU orbitV a hy,rfl⟩

theorem workingSet_compact (a : J) : IsCompact (workingSet G c u v hT cap hcap orbitU orbitV a) := by
  let K := closedBall (0 : Domain) (workingDatum G c u v hT cap hcap orbitU orbitV a).radius
  have hs : K⊆(NormalizedChartTransitionWindow.window (D a).datum).chart.source := by
    intro y hy
    apply (D a).datum.source
    exact ball_subset_closedBall (closedBall_subset_ball
      (ConstructedCommonHodgeWindow.radius_lt (D a).pair.left (D a).pair.right (D a).datum (1/64 : ℝ)) hy)
  have hc : ContinuousOn (fun y => (chartAt Domain (centers (D a).ball.index)).symm
      ((NormalizedChartTransitionWindow.window (D a).datum).chart y)) K :=
    (chartAt Domain (centers (D a).ball.index)).continuousOn_symm.comp
      ((NormalizedChartTransitionWindow.window (D a).datum).chart.continuousOn.mono hs)
      (fun y hy => (parents (D a).ball.index).patch_target
        ((D a).ball.inside (working_chart_inside G c u v hT cap hcap orbitU orbitV a hy)))
  exact (isCompact_closedBall (0 : Domain) _).image_of_continuousOn hc

theorem cutoffSupport_subset_working (a : J) : cutoffSupport G c u v hT cap hcap orbitU orbitV a⊆
    workingSet G c u v hT cap hcap orbitU orbitV a := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := ChartScalarTestExtension.tsupport_subset (centers (D a).ball.index)
    (GeometricFiniteTemporalCutoffCover.PointData.cutoff G c (D a))
    (GeometricFiniteTemporalCutoffCover.PointData.cutoff G c (D a)).hasCompactSupport
    (GeometricFiniteTemporalCutoffCover.PointData.support_target G c (D a)) hx
  have hi := GeometricPhysicalHodgeCutoffData.energy_support_image G c (D a).ball.index (D a).ball.inside
    u v (D a).pair.left (D a).pair.right (D a).datum hy
  obtain ⟨z,hz,he⟩ := hi
  refine ⟨z,?_,?_⟩
  · exact mem_closedBall.mpr ((mem_ball.mp hz).le.trans
      (ConstructedCommonHodgeWindow.inner_radius_le (D a).pair.left (D a).pair.right (D a).datum (1/64 : ℝ)))
  · exact congrArg (chartAt Domain (centers (D a).ball.index)).symm he

/-- The abstraction is only geometric compact containment. Both concrete
families below are constructed from the SAME selected PointData. -/
structure CompactFamily where
  sets : J → Set M
  compact : ∀ a,IsCompact (sets a)
  inside : ∀ a,sets a⊆sourceRegion G c u v hT cap hcap orbitU orbitV a

def cutoffFamily : CompactFamily G c u v hT cap hcap orbitU orbitV where
  sets := cutoffSupport G c u v hT cap hcap orbitU orbitV
  compact := cutoffSupport_compact G c u v hT cap hcap orbitU orbitV
  inside := cutoffSupport_inside G c u v hT cap hcap orbitU orbitV

def workingFamily : CompactFamily G c u v hT cap hcap orbitU orbitV where
  sets := workingSet G c u v hT cap hcap orbitU orbitV
  compact := workingSet_compact G c u v hT cap hcap orbitU orbitV
  inside := workingSet_inside G c u v hT cap hcap orbitU orbitV

namespace CompactFamily
variable {G c u v hT cap hcap orbitU orbitV}
  (R : CompactFamily G c u v hT cap hcap orbitU orbitV)

def point (a b : J) (x : ↥(R.sets a∩R.sets b)) : Local G c u v hT cap hcap orbitU orbitV a b x.val :=
  Classical.choice (nonempty_local G c u v hT cap hcap orbitU orbitV a b
    (R.inside a x.property.1) (R.inside b x.property.2))

theorem exists_pair_cover (a b : J) : ∃ F : Finset ↥(R.sets a∩R.sets b),
    ∀ x∈R.sets a∩R.sets b,∃ q : F,x∈(R.point a b q.val).region := by
  have hK : IsCompact (R.sets a∩R.sets b) := (R.compact a).inter (R.compact b)
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover
    (fun q : ↥(R.sets a∩R.sets b) => (R.point a b q).region)
    (fun q => (R.point a b q).region_open)
    (show R.sets a∩R.sets b⊆⋃ q : ↥(R.sets a∩R.sets b),(R.point a b q).region from
      fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(R.point a b ⟨x,hx⟩).mem_region⟩)
  refine ⟨F,fun x hx => ?_⟩
  obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp (hF hx)
  exact ⟨⟨q,hq⟩,hxq⟩

def pairCover (a b : J) : Finset ↥(R.sets a∩R.sets b) := Classical.choose (R.exists_pair_cover a b)
abbrev PairIndex (a b : J) : Type _ := ↥(R.pairCover a b)

def entry (a b : J) (q : R.PairIndex a b) : Local G c u v hT cap hcap orbitU orbitV a b q.val.val :=
  R.point a b q.val

theorem pair_cover (a b : J) {x : M} (hx : x∈R.sets a∩R.sets b) :
    ∃ q : R.PairIndex a b,x∈(R.entry a b q).region :=
  (Classical.choose_spec (R.exists_pair_cover a b)) x hx

/-- The actual finite index retains BOTH original selected source labels. -/
abbrev Keys : Type _ := Σ a : J,Σ b : J,R.PairIndex a b

theorem keys_finite : Finite R.Keys := by infer_instance

def keyLocal (q : R.Keys) : Local G c u v hT cap hcap orbitU orbitV q.1 q.2.1 q.2.2.val.val :=
  R.entry q.1 q.2.1 q.2.2

def keyRegion (q : R.Keys) : Set M := (R.keyLocal q).region

theorem keyRegion_open (q : R.Keys) : IsOpen (R.keyRegion q) := (R.keyLocal q).region_open

theorem cover (a b : J) {x : M} (hx : x∈R.sets a∩R.sets b) :
    ∃ q : R.Keys,q.1=a ∧ q.2.1=b ∧ x∈R.keyRegion q := by
  obtain ⟨q,hq⟩ := R.pair_cover a b hx
  exact ⟨⟨a,b,q⟩,rfl,rfl,hq⟩

end CompactFamily

abbrev SupportKeys := (cutoffFamily G c u v hT cap hcap orbitU orbitV).Keys
abbrev WorkingKeys := (workingFamily G c u v hT cap hcap orbitU orbitV).Keys

theorem cutoff_cover (a b : J) {x : M}
    (hx : x∈cutoffSupport G c u v hT cap hcap orbitU orbitV a∩
      cutoffSupport G c u v hT cap hcap orbitU orbitV b) :
    ∃ q : SupportKeys G c u v hT cap hcap orbitU orbitV,q.1=a ∧ q.2.1=b ∧
      x∈(cutoffFamily G c u v hT cap hcap orbitU orbitV).keyRegion q :=
  (cutoffFamily G c u v hT cap hcap orbitU orbitV).cover a b hx

theorem working_cover (a b : J) {x : M}
    (hx : x∈workingSet G c u v hT cap hcap orbitU orbitV a∩
      workingSet G c u v hT cap hcap orbitU orbitV b) :
    ∃ q : WorkingKeys G c u v hT cap hcap orbitU orbitV,q.1=a ∧ q.2.1=b ∧
      x∈(workingFamily G c u v hT cap hcap orbitU orbitV).keyRegion q :=
  (workingFamily G c u v hT cap hcap orbitU orbitV).cover a b hx

theorem working_cover_cutoffs (a b : J) {x : M}
    (hx : x∈cutoffSupport G c u v hT cap hcap orbitU orbitV a∩
      cutoffSupport G c u v hT cap hcap orbitU orbitV b) :
    ∃ q : WorkingKeys G c u v hT cap hcap orbitU orbitV,q.1=a ∧ q.2.1=b ∧
      x∈(workingFamily G c u v hT cap hcap orbitU orbitV).keyRegion q :=
  working_cover G c u v hT cap hcap orbitU orbitV a b
    ⟨cutoffSupport_subset_working G c u v hT cap hcap orbitU orbitV a hx.1,
      cutoffSupport_subset_working G c u v hT cap hcap orbitU orbitV b hx.2⟩

def initial (a : J) := (D a).pair.initial
def flow : Fin 2 → Model.StruweTemporalSolution (setting G c) z T := ![u,v]

/-- These are the literal previously selected four outputs. Each ball's
two flows share its original initial node; different balls may differ. -/
def outputs (a : J) : ∀ k : Fin 2,
    GeometricBallTemporalCoulomb.Output G c (D a).ball.index (D a).ball.inside
      (flow G c u v k) hT (initial G c u v hT cap hcap orbitU orbitV a) :=
  Fin.cases (D a).pair.left (fun m => by
    have hm : m=0 := Subsingleton.elim _ _
    subst m
    exact (D a).pair.right)

theorem outputs_zero (a : J) : outputs G c u v hT cap hcap orbitU orbitV a 0=(D a).pair.left := rfl
theorem outputs_one (a : J) : outputs G c u v hT cap hcap orbitU orbitV a 1=(D a).pair.right := rfl

theorem initial_gauge_eq (a : J) :
    ((outputs G c u v hT cap hcap orbitU orbitV a 0).node ⟨0,le_rfl,hT.le⟩).gauge.val=
      ((outputs G c u v hT cap hcap orbitU orbitV a 1).node ⟨0,le_rfl,hT.le⟩).gauge.val :=
  ConstructedTemporalInitialCompatibility.gauge_eq _ _

namespace CompactFamily
variable {G c u v hT cap hcap orbitU orbitV}
  (R : CompactFamily G c u v hT cap hcap orbitU orbitV)

abbrev leftInitial (q : R.Keys) := initial G c u v hT cap hcap orbitU orbitV q.1
abbrev rightInitial (q : R.Keys) := initial G c u v hT cap hcap orbitU orbitV q.2.1
abbrev leftOutputs (q : R.Keys) := outputs G c u v hT cap hcap orbitU orbitV q.1
abbrev rightOutputs (q : R.Keys) := outputs G c u v hT cap hcap orbitU orbitV q.2.1
abbrev leftDatum (q : R.Keys) := (D q.1).datum
abbrev rightDatum (q : R.Keys) := (D q.2.1).datum

theorem left_physical (q : R.Keys) (k : Fin 2) (t : Icc (0 : ℝ) T) :
    ((R.leftOutputs q k).node t).physical=
      GeometricPhysicalBallPath.connectionPath G c (D q.1).ball.index (D q.1).ball.inside (flow G c u v k) t :=
  (R.leftOutputs q k).physical t

theorem right_physical (q : R.Keys) (k : Fin 2) (t : Icc (0 : ℝ) T) :
    ((R.rightOutputs q k).node t).physical=
      GeometricPhysicalBallPath.connectionPath G c (D q.2.1).ball.index (D q.2.1).ball.inside (flow G c u v k) t :=
  (R.rightOutputs q k).physical t

theorem left_initial_gauge_eq (q : R.Keys) :
    ((R.leftOutputs q 0).node ⟨0,le_rfl,hT.le⟩).gauge.val=
      ((R.leftOutputs q 1).node ⟨0,le_rfl,hT.le⟩).gauge.val :=
  initial_gauge_eq G c u v hT cap hcap orbitU orbitV q.1

theorem right_initial_gauge_eq (q : R.Keys) :
    ((R.rightOutputs q 0).node ⟨0,le_rfl,hT.le⟩).gauge.val=
      ((R.rightOutputs q 1).node ⟨0,le_rfl,hT.le⟩).gauge.val :=
  initial_gauge_eq G c u v hT cap hcap orbitU orbitV q.2.1

end CompactFamily

end
end YangMillsUniqueness.Geometry.GeometricSelectedCompactOverlap
