import YangMillsUniqueness.Geometry.GeometricTemporalCurvatureOverlap
import YangMillsUniqueness.Geometry.BundleOverlapRegion
import YangMillsUniqueness.Geometry.MetricPatchSubdomain

/-! Whole open physical-ball overlaps in one actual canonical window.
The compact coefficient set belongs to the canonical parents; only the
open integration region maps into the two original physical balls. -/
namespace YangMillsUniqueness.Geometry.CanonicalPhysicalBallOverlapWindow
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting ManifoldSobolevChart
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M] [CompactSpace M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
local notation "parents" => CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)

def parentClosed (i : Index G c) : Set M := (chartAt Domain (centers i)).symm '' (parents i).K

theorem parentClosed_compact (i : Index G c) : IsCompact (parentClosed G c i) :=
  (parents i).compact.image_of_continuousOn
    ((chartAt Domain (centers i)).continuousOn_symm.mono (parents i).compact_target)

theorem parentClosed_source (i : Index G c) : parentClosed G c i⊆(chartAt Domain (centers i)).source := by
  rintro _ ⟨y,hy,rfl⟩
  exact (chartAt Domain (centers i)).map_target ((parents i).compact_target hy)

theorem parentClosed_frame (i : Index G c) : parentClosed G c i⊆(frames i).baseSet := by
  rintro _ ⟨y,hy,rfl⟩
  exact CompactBundleCover.pointPatch_frame (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i.val hy

def commonBase (i j : Index G c) : Set M :=
  ((chartAt Domain (centers i)).source∩(frames i).baseSet)∩
    ((chartAt Domain (centers j)).source∩(frames j).baseSet)

theorem commonBase_open (i j : Index G c) : IsOpen (commonBase G c i j) :=
  ((chartAt Domain (centers i)).open_source.inter (frames i).open_baseSet).inter
    ((chartAt Domain (centers j)).open_source.inter (frames j).open_baseSet)

def commonSource (i j : Index G c) : Set Domain := chartAt Domain (centers i) '' commonBase G c i j

theorem commonSource_open (i j : Index G c) : IsOpen (commonSource G c i j) :=
  (chartAt Domain (centers i)).isOpen_image_of_subset_source (commonBase_open G c i j) (fun _ h => h.1.1)

theorem commonSource_target (i j : Index G c) : commonSource G c i j⊆(chartAt Domain (centers i)).target := by
  rintro _ ⟨x,hx,rfl⟩
  exact (chartAt Domain (centers i)).map_source hx.1.1

theorem inverse_commonSource (i j : Index G c) :
    MapsTo (chartAt Domain (centers i)).symm (commonSource G c i j) (commonBase G c i j) := by
  rintro _ ⟨x,hx,rfl⟩
  rwa [(chartAt Domain (centers i)).left_inv hx.1.1]

def compactSet (i j : Index G c) : Set Domain :=
  chartAt Domain (centers i) '' (parentClosed G c i∩parentClosed G c j)

theorem compactSet_compact [T2Space M] (i j : Index G c) : IsCompact (compactSet G c i j) :=
  ((parentClosed_compact G c i).inter (parentClosed_compact G c j)).image_of_continuousOn
    ((chartAt Domain (centers i)).continuousOn.mono (fun _ h => parentClosed_source G c i h.1))

theorem compactSet_source (i j : Index G c) : compactSet G c i j⊆commonSource G c i j := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,⟨⟨parentClosed_source G c i hx.1,parentClosed_frame G c i hx.1⟩,
    ⟨parentClosed_source G c j hx.2,parentClosed_frame G c j hx.2⟩⟩,rfl⟩

def ballRegion (i : Index G c) {b : Domain} {r : ℝ} (hB : ball b r⊆(parents i).U) : Set M :=
  (MetricPatchSubdomain.patch (parents i) isOpen_ball hB).region

theorem ballRegion_open (i : Index G c) {b : Domain} {r : ℝ} (hB : ball b r⊆(parents i).U) :
    IsOpen (ballRegion G c i hB) := (MetricPatchSubdomain.patch (parents i) isOpen_ball hB).region_open

theorem ballRegion_subset_parentClosed (i : Index G c) {b : Domain} {r : ℝ} (hB : ball b r⊆(parents i).U) :
    ballRegion G c i hB⊆parentClosed G c i := by
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨y,(parents i).patch_compact (hB hy),rfl⟩

variable (i j : Index G c) {bL bR : Domain} {rL rR : ℝ}
  (hBL : ball bL rL⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
  (hBR : ball bR rR⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) j).U)

def domain : Set Domain := chartAt Domain (centers i) '' (ballRegion G c i hBL∩ballRegion G c j hBR)

theorem domain_open : IsOpen (domain G c i j hBL hBR) :=
  (chartAt Domain (centers i)).isOpen_image_of_subset_source
    ((ballRegion_open G c i hBL).inter (ballRegion_open G c j hBR))
    (fun _ h => parentClosed_source G c i (ballRegion_subset_parentClosed G c i hBL h.1))

theorem domain_subset_compactSet : domain G c i j hBL hBR⊆compactSet G c i j := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,⟨ballRegion_subset_parentClosed G c i hBL hx.1,ballRegion_subset_parentClosed G c j hBR hx.2⟩,rfl⟩


theorem domain_nonempty
    (hne : (ballRegion G c i hBL∩ballRegion G c j hBR).Nonempty) :
    (domain G c i j hBL hBR).Nonempty := hne.image _

theorem commonSource_left : commonSource G c i j⊆(transition (centers i) (centers i)).source :=
  fun _ hy => ⟨commonSource_target G c i j hy,(inverse_commonSource G c i j hy).1.1⟩

theorem commonSource_right : commonSource G c i j⊆(transition (centers i) (centers j)).source :=
  fun _ hy => ⟨commonSource_target G c i j hy,(inverse_commonSource G c i j hy).2.1⟩

def leftChart : OpenPartialHomeomorph Domain Domain :=
  (transition (centers i) (centers i)).restrOpen (commonSource G c i j) (commonSource_open G c i j)

def rightChart : OpenPartialHomeomorph Domain Domain :=
  (transition (centers i) (centers j)).restrOpen (commonSource G c i j) (commonSource_open G c i j)

theorem leftChart_image : leftChart G c i j '' domain G c i j hBL hBR⊆ball bL rL := by
  rintro _ ⟨y,⟨x,hx,rfl⟩,rfl⟩
  change chartAt Domain (centers i) ((chartAt Domain (centers i)).symm (chartAt Domain (centers i) x))∈ball bL rL
  rw [(chartAt Domain (centers i)).left_inv
    ((MetricPatchSubdomain.patch (parents i) isOpen_ball hBL).region_source hx.1)]
  exact ((MetricPatchSubdomain.patch (parents i) isOpen_ball hBL).mem_region_iff.mp hx.1).2

theorem rightChart_image : rightChart G c i j '' domain G c i j hBL hBR⊆ball bR rR := by
  rintro _ ⟨y,⟨x,hx,rfl⟩,rfl⟩
  change chartAt Domain (centers j) ((chartAt Domain (centers i)).symm (chartAt Domain (centers i) x))∈ball bR rR
  rw [(chartAt Domain (centers i)).left_inv
    ((MetricPatchSubdomain.patch (parents i) isOpen_ball hBL).region_source hx.1)]
  exact ((MetricPatchSubdomain.patch (parents j) isOpen_ball hBR).mem_region_iff.mp hx.2).2

variable [IsManifold I (⊤ : ℕ∞) M] [T2Space M]

def overlap (hne : (ballRegion G c i hBL∩ballRegion G c j hBR).Nonempty) :
    BundleAtlasH1Space.Overlap centers parents frames i j where
  center := centers i
  frame := frames i
  frame_mem := by infer_instance
  K := compactSet G c i j
  U := domain G c i j hBL hBR
  compact := compactSet_compact G c i j
  nonempty := (domain_nonempty G c i j hBL hBR hne).mono (domain_subset_compactSet G c i j hBL hBR)
  open_patch := domain_open G c i j hBL hBR
  patch_compact := domain_subset_compactSet G c i j hBL hBR
  leftChart := leftChart G c i j
  rightChart := rightChart G c i j
  left_smooth := ((transition_smooth (centers i) (centers i)).of_le (by simp)).mono inter_subset_left
  left_inverse := ((inverse_transition_smooth (centers i) (centers i)).of_le (by simp)).mono inter_subset_left
  right_smooth := ((transition_smooth (centers i) (centers j)).of_le (by simp)).mono inter_subset_left
  right_inverse := ((inverse_transition_smooth (centers i) (centers j)).of_le (by simp)).mono inter_subset_left
  compact_left := fun _ hy => ⟨commonSource_left G c i j (compactSet_source G c i j hy),compactSet_source G c i j hy⟩
  compact_right := fun _ hy => ⟨commonSource_right G c i j (compactSet_source G c i j hy),compactSet_source G c i j hy⟩
  left_source := inter_subset_left
  right_source := inter_subset_left
  left_agrees := fun _ _ => rfl
  right_agrees := fun _ _ => rfl
  left_base := (chartAt Domain (centers i)).continuousOn_symm.mono
    (inter_subset_right.trans (commonSource_target G c i j))
  right_base := (chartAt Domain (centers i)).continuousOn_symm.mono
    (inter_subset_right.trans (commonSource_target G c i j))
  left_frame_domain := fun _ hy => ⟨(inverse_commonSource G c i j hy.2).1.2,(inverse_commonSource G c i j hy.2).1.2⟩
  right_frame_domain := fun _ hy => ⟨(inverse_commonSource G c i j hy.2).2.2,(inverse_commonSource G c i j hy.2).1.2⟩
  left_image := (leftChart_image G c i j hBL hBR).trans hBL
  right_image := (rightChart_image G c i j hBL hBR).trans hBR


variable (hne : (ballRegion G c i hBL∩ballRegion G c j hBR).Nonempty)

theorem overlap_K : (overlap G c i j hBL hBR hne).K=compactSet G c i j := rfl

theorem overlap_U : (overlap G c i j hBL hBR hne).U=domain G c i j hBL hBR := rfl

theorem overlap_center : (overlap G c i j hBL hBR hne).center=centers i := rfl

theorem overlap_frame : (overlap G c i j hBL hBR hne).frame=frames i := rfl

theorem overlap_leftChart : (overlap G c i j hBL hBR hne).leftChart=leftChart G c i j := rfl

theorem overlap_rightChart : (overlap G c i j hBL hBR hne).rightChart=rightChart G c i j := rfl

theorem overlap_left_image :
    (overlap G c i j hBL hBR hne).leftChart '' (overlap G c i j hBL hBR hne).U⊆ball bL rL :=
  leftChart_image G c i j hBL hBR

theorem overlap_right_image :
    (overlap G c i j hBL hBR hne).rightChart '' (overlap G c i j hBL hBR hne).U⊆ball bR rR :=
  rightChart_image G c i j hBL hBR

theorem overlap_region : BundleOverlapRegion.region (overlap G c i j hBL hBR hne)=
    ballRegion G c i hBL∩ballRegion G c j hBR := by
  change (chartAt Domain (centers i)).symm ''
    (chartAt Domain (centers i) '' (ballRegion G c i hBL∩ballRegion G c j hBR))=_
  ext x
  constructor
  · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
    rwa [(chartAt Domain (centers i)).left_inv
      ((MetricPatchSubdomain.patch (parents i) isOpen_ball hBL).region_source hz.1)]
  · intro hx
    refine ⟨chartAt Domain (centers i) x,⟨x,hx,rfl⟩,?_⟩
    exact (chartAt Domain (centers i)).left_inv
      ((MetricPatchSubdomain.patch (parents i) isOpen_ball hBL).region_source hx.1)

theorem overlap_left_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
    (overlap G c i j hBL hBR hne).leftChart (overlap G c i j hBL hBR hne).leftChart.source :=
  (transition_smooth (centers i) (centers i)).mono inter_subset_left

theorem overlap_right_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
    (overlap G c i j hBL hBR hne).rightChart (overlap G c i j hBL hBR hne).rightChart.source :=
  (transition_smooth (centers i) (centers j)).mono inter_subset_left

theorem leftWindow_image : (BundleOverlapWeakH1.leftWindow2 (overlap G c i j hBL hBR hne)).toWindow.image⊆ball bL rL :=
  overlap_left_image G c i j hBL hBR hne

theorem rightWindow_image : (BundleOverlapWeakH1.rightWindow2 (overlap G c i j hBL hBR hne)).toWindow.image⊆ball bR rR :=
  overlap_right_image G c i j hBL hBR hne

theorem principalTransition_eq (y : Domain) :
    GeometricTemporalCurvatureOverlap.principalTransition G c (overlap G c i j hBL hBR hne) y=
      (CocycleCanonicalFrames.frameData G c).transition j i ((chartAt Domain (centers i)).symm y) := rfl

end
end YangMillsUniqueness.Geometry.CanonicalPhysicalBallOverlapWindow
