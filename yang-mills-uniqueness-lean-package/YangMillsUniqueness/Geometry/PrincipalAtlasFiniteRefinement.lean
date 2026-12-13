import YangMillsUniqueness.Geometry.PrincipalAtlasH1LocalTransport
import YangMillsUniqueness.Geometry.CocycleCanonicalFrames
import YangMillsUniqueness.Geometry.CocycleWeakFlowSetting

/-! A genuine FIXED original coordinate/principal-frame patch atlas has a
finite compact refinement on every full canonical closed parent. All
source balls and transport windows are chosen before gauges or flows.
No partition, derivative patching or norm-identification premise occurs. -/
namespace YangMillsUniqueness.Geometry.PrincipalAtlasFiniteRefinement
noncomputable section
open Bundle Manifold Set Filter Metric Spatial
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [CompactSpace M] (G : ClosedMatrixGroup rank)
  (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

/-- An actual fixed source atlas, rather than a source-norm compatibility
contract. In particular its patches need not be balls. -/
structure Atlas (A : Type*) where
  centers : A → M
  frameIndex : A → ι
  patches : ∀ a, IntrinsicMetricPatch.Patch (centers a)
  closed_frame : ∀ a, MapsTo (chartAt Domain (centers a)).symm (patches a).K (c.baseSet (frameIndex a))
  covers : ∀ x : M, ∃ a, x ∈ (patches a).region

local notation "J" => CocycleWeakFlowSetting.Index G c
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "canonicalCenters" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "canonicalPatches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "canonicalLabel" => CocycleCanonicalFrames.frameIndex G c

/-- This particular fixed finite ORIGINAL-frame atlas is available without
assuming one. The main refinement below admits any genuine source atlas. -/
def canonicalAtlas : Atlas G c J where
  centers := canonicalCenters
  frameIndex := canonicalLabel
  patches := canonicalPatches
  closed_frame a := CompactBundleCover.pointPatch_frame (rank := rank) (E := AmbientFiber) a.val
  covers := CompactBundleCover.covers (rank := rank) (E := AmbientFiber)

theorem canonicalAtlas_frameIndex (a : J) :
    (canonicalAtlas G c).frameIndex a = c.indexAt a.val := rfl

variable {A : Type*} [Fintype A] (a : Atlas G c A) (j : CocycleWeakFlowSetting.Index G c)

def sourceCenter (y : Domain) (l : A) : Domain :=
  chartAt Domain (a.centers l) ((chartAt Domain (canonicalCenters j)).symm y)

/-- An original source ball compactly inside the original open patch,
and the actual chart/frame transport window about a canonical point. -/
structure PointData (y : Domain) where
  sourceIndex : A
  sourceRadius : ℝ
  sourcePositive : 0 < sourceRadius
  sourceClosed : closedBall (sourceCenter G c a j y sourceIndex) sourceRadius ⊆ (a.patches sourceIndex).U
  transport : PrincipalAtlasH1LocalTransport.Data G c (canonicalCenters j) (a.centers sourceIndex)
    (a.frameIndex sourceIndex) (canonicalLabel j) y (sourceCenter G c a j y sourceIndex) sourceRadius

omit [Fintype A] in
theorem nonempty_pointData {y : Domain} (hy : y ∈ (canonicalPatches j).K) :
    Nonempty (PointData G c a j y) := by
  let x := (chartAt Domain (canonicalCenters j)).symm y
  obtain ⟨l,hl⟩ := a.covers x
  have hleft : x ∈ (chartAt Domain (canonicalCenters j)).source :=
    (chartAt Domain (canonicalCenters j)).map_target ((canonicalPatches j).compact_target hy)
  have hright : x ∈ (chartAt Domain (a.centers l)).source := (a.patches l).region_source hl
  have hcoord : sourceCenter G c a j y l ∈ (a.patches l).U :=
    ((a.patches l).mem_region_iff.mp hl).2
  obtain ⟨R,hR,hRU⟩ := Metric.mem_nhds_iff.mp ((a.patches l).open_patch.mem_nhds hcoord)
  have hclosed : closedBall (sourceCenter G c a j y l) (R/2) ⊆ (a.patches l).U :=
    (closedBall_subset_ball (half_lt_self hR)).trans hRU
  have hsource : y ∈ PrincipalAtlasH1LocalTransport.source G c (canonicalCenters j) (a.centers l)
      (a.frameIndex l) (canonicalLabel j) := by
    refine ⟨x,⟨⟨?_,?_⟩,⟨hleft,hright⟩⟩,?_⟩
    · have h := a.closed_frame l ((a.patches l).patch_compact hcoord)
      change (chartAt Domain (a.centers l)).symm (chartAt Domain (a.centers l) x) ∈ _ at h
      change x ∈ _
      rwa [(chartAt Domain (a.centers l)).left_inv hright] at h
    · exact CompactBundleCover.pointPatch_frame (rank := rank) (E := AmbientFiber) j.val hy
    · exact (chartAt Domain (canonicalCenters j)).right_inv ((canonicalPatches j).compact_target hy)
  have himage : ManifoldSobolevChart.transition (canonicalCenters j) (a.centers l) y ∈
      ball (sourceCenter G c a j y l) (R/2) := by
    change sourceCenter G c a j y l ∈ ball (sourceCenter G c a j y l) (R/2)
    exact mem_ball_self (half_pos hR)
  obtain ⟨d⟩ := PrincipalAtlasH1LocalTransport.nonempty_data G c (canonicalCenters j) (a.centers l)
    (a.frameIndex l) (canonicalLabel j) y (sourceCenter G c a j y l) (R/2) hsource himage
  exact ⟨⟨l,R/2,half_pos hR,hclosed,d⟩⟩

def pointData (q : (canonicalPatches j).K) : PointData G c a j q.val :=
  Classical.choice (nonempty_pointData G c a j q.property)

def targetBall (q : (canonicalPatches j).K) : Set Domain :=
  ball q.val (pointData G c a j q).transport.radius

omit [Fintype A] in
theorem targetBall_open (q : (canonicalPatches j).K) : IsOpen (targetBall G c a j q) := isOpen_ball

omit [Fintype A] in
theorem targetBall_mem (q : (canonicalPatches j).K) : q.val ∈ targetBall G c a j q :=
  mem_ball_self (pointData G c a j q).transport.positive

omit [Fintype A] in
theorem exists_finite_cover : ∃ F : Finset (canonicalPatches j).K,
    ∀ y ∈ (canonicalPatches j).K, ∃ q : F, y ∈ targetBall G c a j q.val := by
  obtain ⟨F,hF⟩ := (canonicalPatches j).compact.elim_finite_subcover
    (targetBall G c a j) (targetBall_open G c a j)
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,targetBall_mem G c a j ⟨y,hy⟩⟩)
  refine ⟨F,fun y hy => ?_⟩
  obtain ⟨q,hq,hyq⟩ := mem_iUnion₂.mp (hF hy)
  exact ⟨⟨q,hq⟩,hyq⟩

def indices : Finset (canonicalPatches j).K := Classical.choose (exists_finite_cover G c a j)

omit [Fintype A] in
theorem covers {y : Domain} (hy : y ∈ (canonicalPatches j).K) :
    ∃ q : indices G c a j, y ∈ targetBall G c a j q.val :=
  Classical.choose_spec (exists_finite_cover G c a j) y hy

def data (q : indices G c a j) : PointData G c a j q.val.val := pointData G c a j q.val

def originalIndex (q : indices G c a j) : A := (data G c a j q).sourceIndex

def sourceRadius (q : indices G c a j) : ℝ := (data G c a j q).sourceRadius

def sourceBall (q : indices G c a j) : Set Domain :=
  ball (sourceCenter G c a j q.val.val (originalIndex G c a j q)) (sourceRadius G c a j q)

omit [Fintype A] in
theorem sourceRadius_pos (q : indices G c a j) : 0 < sourceRadius G c a j q :=
  (data G c a j q).sourcePositive

omit [Fintype A] in
theorem sourceClosed_subset (q : indices G c a j) :
    closedBall (sourceCenter G c a j q.val.val (originalIndex G c a j q)) (sourceRadius G c a j q)
      ⊆ (a.patches (originalIndex G c a j q)).U := (data G c a j q).sourceClosed

omit [Fintype A] in
theorem sourceBall_subset (q : indices G c a j) :
    sourceBall G c a j q ⊆ (a.patches (originalIndex G c a j q)).U :=
  ball_subset_closedBall.trans (sourceClosed_subset G c a j q)

def transport (q : indices G c a j) := (data G c a j q).transport

omit [Fintype A] in
theorem targetCenter_mem (q : indices G c a j) : q.val.val ∈ (canonicalPatches j).K := q.val.property

omit [Fintype A] in
theorem targetBall_within (q : indices G c a j) :
    targetBall G c a j q.val ⊆ PrincipalAtlasH1LocalTransport.source G c (canonicalCenters j)
      (a.centers (originalIndex G c a j q)) (a.frameIndex (originalIndex G c a j q)) (canonicalLabel j) :=
  ball_subset_closedBall.trans (transport G c a j q).within

variable [IsManifold I (⊤ : ℕ∞) M]

omit [Fintype A] in
theorem image_subset (q : indices G c a j) :
    (PrincipalAtlasH1LocalTransport.window G c (canonicalCenters j)
      (a.centers (originalIndex G c a j q)) (a.frameIndex (originalIndex G c a j q)) (canonicalLabel j)
      q.val.val (sourceCenter G c a j q.val.val (originalIndex G c a j q)) (sourceRadius G c a j q)
      (transport G c a j q)).image ⊆ sourceBall G c a j q :=
  PrincipalAtlasH1LocalTransport.window_image G c (canonicalCenters j)
    (a.centers (originalIndex G c a j q)) (a.frameIndex (originalIndex G c a j q)) (canonicalLabel j)
    q.val.val (sourceCenter G c a j q.val.val (originalIndex G c a j q)) (sourceRadius G c a j q)
    (transport G c a j q)

end
end YangMillsUniqueness.Geometry.PrincipalAtlasFiniteRefinement
