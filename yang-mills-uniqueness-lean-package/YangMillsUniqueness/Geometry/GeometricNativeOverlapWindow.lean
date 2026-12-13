import YangMillsUniqueness.Geometry.GeometricSelectedNativeCutoffCover
import YangMillsUniqueness.Geometry.CanonicalPhysicalBallOverlapWindow

/-! The SAME native cutoff piece lives on the image of the actual
whole-overlap window, oriented LEFT selected cutoff / RIGHT base ball. -/
namespace YangMillsUniqueness.Geometry.GeometricNativeOverlapWindow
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
  (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (cap : Index G c → ℝ) (hcap : ∀ i,0<cap i)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
  {q : M} (D : GeometricFiniteTemporalCutoffCover.PointData G c u v hT cap q)

local notation "J" => GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV
local notation "selected" => GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV
local notation "baseBall" => GeometricSelectedNativeCutoffCover.nativeBall G c u v hT cap D
local notation "baseInverse" => GeometricSelectedNativeCutoffCover.inverse G c u v hT cap D
local notation "μ" => GeometricSelectedNativeCutoffCover.nativeMeasure G c u v hT cap D

variable (j : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)
local notation "intersection" => GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV D j

def overlap (hne : (intersection).Nonempty) :
    GeometricTemporalCurvatureOverlap.Overlap G c (selected j).ball.index D.ball.index :=
  CanonicalPhysicalBallOverlapWindow.overlap G c (selected j).ball.index D.ball.index
    (selected j).ball.inside D.ball.inside
    (show (CanonicalPhysicalBallOverlapWindow.ballRegion G c (selected j).ball.index (selected j).ball.inside∩
      CanonicalPhysicalBallOverlapWindow.ballRegion G c D.ball.index D.ball.inside).Nonempty from
      hne.mono (fun _ hx => ⟨hx.2,hx.1⟩))

variable (hne : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV D j).Nonempty)
local notation "o" => overlap G c u v hT cap hcap orbitU orbitV D j hne

def leftWindow : C2ChartCoefficients.Window2 := BundleOverlapWeakH1.leftWindow2 o
def rightWindow : C2ChartCoefficients.Window2 := BundleOverlapWeakH1.rightWindow2 o

theorem region_eq : BundleOverlapRegion.region o=intersection :=
  (CanonicalPhysicalBallOverlapWindow.overlap_region G c (selected j).ball.index D.ball.index
    (selected j).ball.inside D.ball.inside _).trans (inter_comm _ _)

theorem right_image_iff (y : Domain) :
    y∈(rightWindow G c u v hT cap hcap orbitU orbitV D j hne).toWindow.image↔
      y∈baseBall∧baseInverse y∈GeometricFiniteTemporalCutoffCover.PointData.domain G c (selected j) := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    change x∈(chartAt Domain (CompactBundleCover.centers (selected j).ball.index)) ''
      (GeometricFiniteTemporalCutoffCover.PointData.domain G c (selected j)∩
        GeometricFiniteTemporalCutoffCover.PointData.domain G c D) at hx
    obtain ⟨z,hz,rfl⟩ := hx
    have hleft := (GeometricFiniteTemporalCutoffCover.PointData.sourcePatch G c (selected j)).region_source hz.1
    have hright := (GeometricFiniteTemporalCutoffCover.PointData.sourcePatch G c D).region_source hz.2
    have he : (o).rightChart (chartAt Domain (CompactBundleCover.centers (selected j).ball.index) z)=
        chartAt Domain (CompactBundleCover.centers D.ball.index) z := by
      change (chartAt Domain (CompactBundleCover.centers D.ball.index))
        ((chartAt Domain (CompactBundleCover.centers (selected j).ball.index)).symm
          (chartAt Domain (CompactBundleCover.centers (selected j).ball.index) z))=_
      rw [(chartAt Domain (CompactBundleCover.centers (selected j).ball.index)).left_inv hleft]
    change (o).rightChart (chartAt Domain (CompactBundleCover.centers (selected j).ball.index) z)∈baseBall∧
      baseInverse ((o).rightChart (chartAt Domain (CompactBundleCover.centers (selected j).ball.index) z))∈
        GeometricFiniteTemporalCutoffCover.PointData.domain G c (selected j)
    rw [he]
    refine ⟨(GeometricFiniteTemporalCutoffCover.PointData.sourcePatch G c D).mem_region_iff.mp hz.2 |>.2,?_⟩
    change (chartAt Domain (CompactBundleCover.centers D.ball.index)).symm
      (chartAt Domain (CompactBundleCover.centers D.ball.index) z)∈
        GeometricFiniteTemporalCutoffCover.PointData.domain G c (selected j)
    rw [(chartAt Domain (CompactBundleCover.centers D.ball.index)).left_inv hright]
    exact hz.1
  · rintro ⟨hy,hj⟩
    have hb := GeometricSelectedNativeCutoffCover.inverse_mem_domain G c u v hT cap D hy
    have ht := GeometricSelectedNativeCutoffCover.nativeBall_target G c u v hT cap D hy
    refine ⟨chartAt Domain (CompactBundleCover.centers (selected j).ball.index) (baseInverse y),?_,?_⟩
    · change chartAt Domain (CompactBundleCover.centers (selected j).ball.index) (baseInverse y)∈
        (chartAt Domain (CompactBundleCover.centers (selected j).ball.index)) ''
          (GeometricFiniteTemporalCutoffCover.PointData.domain G c (selected j)∩
            GeometricFiniteTemporalCutoffCover.PointData.domain G c D)
      exact ⟨baseInverse y,⟨hj,hb⟩,rfl⟩
    · change (chartAt Domain (CompactBundleCover.centers D.ball.index))
        ((chartAt Domain (CompactBundleCover.centers (selected j).ball.index)).symm
          (chartAt Domain (CompactBundleCover.centers (selected j).ball.index) (baseInverse y)))=y
      rw [(chartAt Domain (CompactBundleCover.centers (selected j).ball.index)).left_inv
        ((GeometricFiniteTemporalCutoffCover.PointData.sourcePatch G c (selected j)).region_source hj)]
      exact (chartAt Domain (CompactBundleCover.centers D.ball.index)).right_inv ht

theorem right_image_subset :
    (rightWindow G c u v hT cap hcap orbitU orbitV D j hne).toWindow.image⊆baseBall :=
  fun y hy => ((right_image_iff G c u v hT cap hcap orbitU orbitV D j hne y).mp hy).1

theorem left_image_subset :
    (leftWindow G c u v hT cap hcap orbitU orbitV D j hne).toWindow.image⊆
      GeometricSelectedNativeCutoffCover.nativeBall G c u v hT cap (selected j) :=
  CanonicalPhysicalBallOverlapWindow.leftWindow_image G c (selected j).ball.index D.ball.index
    (selected j).ball.inside D.ball.inside _

theorem targetMeasure_le :
    (rightWindow G c u v hT cap hcap orbitU orbitV D j hne).toWindow.targetMeasure≤μ :=
  Measure.restrict_mono (right_image_subset G c u v hT cap hcap orbitU orbitV D j hne) le_rfl

def weight (x : Domain) : ℝ :=
  GeometricFiniteTemporalCutoffCover.PointData.cutoff G c (selected j) ((o).leftChart x)

theorem weight_eq_global {x : Domain} (hx : x∈(o).U) :
    weight G c u v hT cap hcap orbitU orbitV D j hne x=
      GeometricFiniteTemporalCutoffCover.PointData.value G c (selected j)
        ((chartAt Domain (o).center).symm x) := by
  have hs := (o).left_source ((o).compact_left ((o).patch_compact hx))
  have hsource : (chartAt Domain (o).center).symm x∈
      (chartAt Domain (CompactBundleCover.centers (selected j).ball.index)).source := hs.2
  have hp := ChartScalarTestExtension.pullback_of_mem
    (CompactBundleCover.centers (selected j).ball.index)
    (GeometricFiniteTemporalCutoffCover.PointData.cutoff G c (selected j)) hsource
  change GeometricFiniteTemporalCutoffCover.PointData.cutoff G c (selected j) ((o).leftChart x)=_
  rw [GeometricFiniteTemporalCutoffCover.PointData.value,hp,
    (o).left_agrees ((o).compact_left ((o).patch_compact hx))]
  rfl

theorem weight_inverse {y : Domain}
    (hy : y∈(rightWindow G c u v hT cap hcap orbitU orbitV D j hne).toWindow.image) :
    weight G c u v hT cap hcap orbitU orbitV D j hne
      (NonlinearChartMeasure.point (o).rightChart.symm y)=
        GeometricSelectedNativeCutoffCover.scalar G c u v hT cap hcap orbitU orbitV D j y := by
  obtain ⟨x,hx,rfl⟩ := hy
  have hs := (o).compact_right ((o).patch_compact hx)
  change weight G c u v hT cap hcap orbitU orbitV D j hne
    (NonlinearChartMeasure.point (o).rightChart.symm ((o).rightChart x))=
      GeometricSelectedNativeCutoffCover.scalar G c u v hT cap hcap orbitU orbitV D j ((o).rightChart x)
  rw [NonlinearChartMeasure.point_eq _ ((o).rightChart.map_source hs),(o).rightChart.left_inv hs]
  have he : baseInverse ((o).rightChart x)=(chartAt Domain (o).center).symm x := by
    rw [(o).right_agrees hs]
    change (chartAt Domain (CompactBundleCover.centers D.ball.index)).symm
      (chartAt Domain (CompactBundleCover.centers D.ball.index) ((chartAt Domain (o).center).symm x))=_
    exact (chartAt Domain (CompactBundleCover.centers D.ball.index)).left_inv ((o).right_source hs).2
  change weight G c u v hT cap hcap orbitU orbitV D j hne x=
    GeometricFiniteTemporalCutoffCover.PointData.value G c (selected j) (baseInverse ((o).rightChart x))
  rw [he]
  exact weight_eq_global G c u v hT cap hcap orbitU orbitV D j hne hx

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem nativePiece_vanishes_off_image (F : Lp V 2 μ) :
    ∀ᵐ y ∂μ,y∉(rightWindow G c u v hT cap hcap orbitU orbitV D j hne).toWindow.image→
      GeometricSelectedNativeCutoffCover.nativePiece G c u v hT cap hcap orbitU orbitV D j F y=0 := by
  filter_upwards [GeometricSelectedNativeCutoffCover.nativePiece_vanishes_ae G c u v hT cap hcap orbitU orbitV D j F,
    ae_restrict_mem isOpen_ball.measurableSet] with y hz hy hn
  apply hz
  intro hi
  exact hn ((right_image_iff G c u v hT cap hcap orbitU orbitV D j hne y).mpr ⟨hy,hi.2⟩)

theorem nativePiece_eq_zero_of_empty (hempty : ¬(intersection).Nonempty) (F : Lp V 2 μ) :
    GeometricSelectedNativeCutoffCover.nativePiece G c u v hT cap hcap orbitU orbitV D j F=0 := by
  apply Lp.ext
  filter_upwards [GeometricSelectedNativeCutoffCover.nativePiece_vanishes_ae G c u v hT cap hcap orbitU orbitV D j F,
    Lp.coeFn_zero V 2 μ] with y hz hzero
  exact (hz (fun hi => hempty ⟨baseInverse y,hi⟩)).trans hzero.symm

end
end YangMillsUniqueness.Geometry.GeometricNativeOverlapWindow
