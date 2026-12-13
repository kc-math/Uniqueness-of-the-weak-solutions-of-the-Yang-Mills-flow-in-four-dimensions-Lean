import YangMillsUniqueness.Geometry.SmallMetricBoundaryCollar
import YangMillsUniqueness.Spatial.C2ChartWeakCurvature
import YangMillsUniqueness.Gauge.ChartSobolevGauge

/-! Actual full-unit-ball C2 windows for the constructed collar map and
its inverse. Their measure, composition, Jacobian and Hessian bounds are
the constructed compact-window bounds, with no comparison contract. -/

namespace YangMillsUniqueness.Geometry.CollarSobolevWindow
noncomputable section
open MeasureTheory Spatial Set Metric Filter
open WeakCoulombAlignment NonlinearChartMeasure C2ChartCoefficients
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
variable {B : MetricRadialTransverse.Coefficients}
  (d : SmallMetricBoundaryCollar.Data B) (r : ℝ) (hr : |r|<d.radius)

def forward : C2ChartCoefficients.Window2 where
  chart := (SmallMetricBoundaryCollar.homeomorph d r hr).toOpenPartialHomeomorph
  smooth := (SmallMetricBoundaryCollar.map_smooth d r hr).of_le (by simp) |>.contDiffOn
  inverse_smooth := (SmallMetricBoundaryCollar.inverse_smooth d r hr).of_le (by simp) |>.contDiffOn
  K := closedBall (0 : Domain) 1
  compact := isCompact_closedBall _ _
  nonempty := ⟨0,mem_closedBall_self (by norm_num)⟩
  compact_source := subset_univ _
  U := ball (0 : Domain) 1
  open_patch := isOpen_ball
  patch_compact := ball_subset_closedBall
  smooth_two := ((SmallMetricBoundaryCollar.map_smooth d r hr).of_le (m := 2)
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn

def backward : C2ChartCoefficients.Window2 where
  chart := (SmallMetricBoundaryCollar.homeomorph d r hr).symm.toOpenPartialHomeomorph
  smooth := (SmallMetricBoundaryCollar.inverse_smooth d r hr).of_le (by simp) |>.contDiffOn
  inverse_smooth := (SmallMetricBoundaryCollar.map_smooth d r hr).of_le (by simp) |>.contDiffOn
  K := closedBall (0 : Domain) 1
  compact := isCompact_closedBall _ _
  nonempty := ⟨0,mem_closedBall_self (by norm_num)⟩
  compact_source := subset_univ _
  U := ball (0 : Domain) 1
  open_patch := isOpen_ball
  patch_compact := ball_subset_closedBall
  smooth_two := ((SmallMetricBoundaryCollar.inverse_smooth d r hr).of_le (m := 2)
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn

theorem forward_apply (x : Domain) :
    (forward d r hr).chart x=SmallMetricBoundaryCollar.map B r x := rfl

theorem backward_apply (x : Domain) :
    (backward d r hr).chart x=(SmallMetricBoundaryCollar.homeomorph d r hr).symm x := rfl

theorem forward_image : (forward d r hr).toWindow.image=ball (0 : Domain) 1 :=
  SmallMetricBoundaryCollar.image_ball d r hr

theorem backward_image : (backward d r hr).toWindow.image=ball (0 : Domain) 1 := by
  let H := SmallMetricBoundaryCollar.homeomorph d r hr
  change H.symm '' ball (0 : Domain) 1=ball (0 : Domain) 1
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have hx' : x∈H '' ball (0 : Domain) 1 := by
      rw [SmallMetricBoundaryCollar.image_ball]
      exact hx
    obtain ⟨y,hy,he⟩ := hx'
    rw [← he,H.symm_apply_apply]
    exact hy
  · intro x hx
    refine ⟨H x,?_,H.symm_apply_apply x⟩
    have hx' : H x∈H '' ball (0 : Domain) 1 := ⟨x,hx,rfl⟩
    rwa [SmallMetricBoundaryCollar.image_ball] at hx'

theorem backward_image_subset : (backward d r hr).toWindow.image⊆ball (0 : Domain) 1 :=
  (backward_image d r hr).subset

theorem forward_image_subset : (forward d r hr).toWindow.image⊆ball (0 : Domain) 1 :=
  (forward_image d r hr).subset

theorem forward_point (x : Domain) :
    point (forward d r hr).chart x=SmallMetricBoundaryCollar.map B r x :=
  point_eq _ (mem_univ x)

theorem backward_point (x : Domain) :
    point (backward d r hr).chart x=(SmallMetricBoundaryCollar.homeomorph d r hr).symm x :=
  point_eq _ (mem_univ x)

/-- Both directions transport arbitrary null sets for the actual
restricted Lebesgue measure on the full coordinate unit ball. -/
theorem forward_quasi : QuasiMeasurePreserving
    (point (forward d r hr).chart) (domainMeasure (ball (0 : Domain) 1))
      (domainMeasure (ball (0 : Domain) 1)) := by
  have h := (forward d r hr).toWindow.quasi_forward
  change QuasiMeasurePreserving (point (forward d r hr).chart)
    (domainMeasure (ball (0 : Domain) 1))
    (domainMeasure (forward d r hr).toWindow.image) at h
  rwa [forward_image] at h

theorem backward_quasi : QuasiMeasurePreserving
    (point (backward d r hr).chart) (domainMeasure (ball (0 : Domain) 1))
      (domainMeasure (ball (0 : Domain) 1)) := by
  have h := (backward d r hr).toWindow.quasi_forward
  change QuasiMeasurePreserving (point (backward d r hr).chart)
    (domainMeasure (ball (0 : Domain) 1))
    (domainMeasure (backward d r hr).toWindow.image) at h
  rwa [backward_image] at h

end
end YangMillsUniqueness.Geometry.CollarSobolevWindow
