import YangMillsUniqueness.Spatial.C2ChartCoefficients
import YangMillsUniqueness.Spatial.BumpScalarProductData

/-! The actual inverse compact chart window, its exact image recovery,
and genuine compact physical cutoffs inside its source. -/
namespace YangMillsUniqueness.Spatial.InverseC2ChartWindow
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment C2ChartCoefficients NonlinearChartMeasure
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable (w : Window2) (hInv : ContDiffOn ℝ 2 w.chart.symm w.chart.target)

def inverse : Window2 where
  chart := w.chart.symm
  smooth := w.inverse_smooth
  inverse_smooth := w.smooth
  K := w.chart '' w.K
  compact := w.compact.image_of_continuousOn (w.chart.continuousOn.mono w.compact_source)
  nonempty := w.nonempty.image w.chart
  compact_source := by
    rintro _ ⟨x,hx,rfl⟩
    exact w.chart.map_source (w.compact_source hx)
  U := w.toWindow.image
  open_patch := w.toWindow.image_open
  patch_compact := image_mono w.patch_compact
  smooth_two := hInv

theorem inverse_chart : (inverse w hInv).chart=w.chart.symm := rfl

theorem inverse_U : (inverse w hInv).U=w.toWindow.image := rfl

theorem inverse_image : (inverse w hInv).toWindow.image=w.U := by
  ext x
  constructor
  · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
    change w.chart.symm (w.chart z)∈w.U
    simpa only [w.chart.left_inv (w.patch_source hz)] using hz
  · intro hx
    exact ⟨w.chart x,⟨x,hx,rfl⟩,w.chart.left_inv (w.patch_source hx)⟩

structure Neighborhood (x : Domain) where
  radius : ℝ
  positive : 0<radius
  ball_image : ball x radius⊆w.toWindow.image

omit hInv in
theorem nonempty_neighborhood {x : Domain} (hx : x∈w.toWindow.image) : Nonempty (Neighborhood w x) := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (w.toWindow.image_open.mem_nhds hx)
  exact ⟨⟨r,hr,hsub⟩⟩

def neighborhood {x : Domain} (hx : x∈w.toWindow.image) : Neighborhood w x :=
  Classical.choice (nonempty_neighborhood w hx)

def cutoff {x : Domain} (hx : x∈w.toWindow.image) : ContDiffBump x :=
  BumpScalarProductData.cutoff x (neighborhood w hx).positive

omit hInv in
theorem cutoff_support {x : Domain} (hx : x∈w.toWindow.image) : tsupport (cutoff w hx)⊆w.toWindow.image :=
  (BumpScalarProductData.support_inside x (neighborhood w hx).positive).trans (neighborhood w hx).ball_image

omit hInv in
theorem cutoff_one {x : Domain} (hx : x∈w.toWindow.image) : cutoff w hx x=1 := by
  apply BumpScalarProductData.one x (neighborhood w hx).positive
  exact mem_closedBall_self (div_nonneg (neighborhood w hx).positive.le (by norm_num))

end
end YangMillsUniqueness.Spatial.InverseC2ChartWindow
