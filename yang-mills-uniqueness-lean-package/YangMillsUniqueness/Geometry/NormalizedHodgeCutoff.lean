import YangMillsUniqueness.Geometry.NormalizedSmoothTwoFormFlux
import YangMillsUniqueness.Geometry.NormalizedChartTransitionWindow
import YangMillsUniqueness.Spatial.WeakCutoff

/-! A genuine compact cutoff lies strictly inside BOTH the actual
normalized transition window and the region where the smooth metric
extension equals the actual normalized coefficients. Its derivative
bound is constructed from compactness. -/

namespace YangMillsUniqueness.Geometry.NormalizedHodgeCutoff
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {p q : M} {b : Domain} {r δ : ℝ} (d : NormalizedChartTransitionWindow.Data p q b r)
  (s : NormalizedTwoFormFluxSmallness.SmallBall q δ)

def radius : ℝ := min (d.radius/2) (s.radius/8)

theorem positive : 0<radius d s := lt_min (div_pos d.positive (by norm_num)) (div_pos s.positive (by norm_num))

def cutoff : ContDiffBump (0 : Domain) where
  rIn := radius d s/2
  rOut := radius d s
  rIn_pos := div_pos (positive d s) (by norm_num)
  rIn_lt_rOut := by linarith [positive d s]

theorem support_window : tsupport (cutoff d s)⊆(NormalizedChartTransitionWindow.window d).U := by
  rw [(cutoff d s).tsupport_eq]
  apply closedBall_subset_ball
  change radius d s<d.radius
  exact (min_le_left _ _).trans_lt (by linarith [d.positive])

theorem support_metric : tsupport (cutoff d s)⊆ball (0 : Domain) (s.radius/4) := by
  rw [(cutoff d s).tsupport_eq]
  apply closedBall_subset_ball
  change radius d s<s.radius/4
  exact (min_le_right _ _).trans_lt (by linarith [s.positive])

theorem norm_le_one (x : Domain) : ‖cutoff d s x‖≤1 := by
  rw [Real.norm_of_nonneg (cutoff d s).nonneg]
  exact (cutoff d s).le_one

theorem one {x : Domain} (hx : x∈closedBall (0 : Domain) (radius d s/2)) : cutoff d s x=1 :=
  (cutoff d s).one_of_mem_closedBall hx

def derivativeBound : ℝ := Classical.choose (WeakCutoff.exists_scalarGradient_bound
  (show ContDiff ℝ 1 (cutoff d s) from (cutoff d s).contDiff) (cutoff d s).hasCompactSupport)

theorem derivativeBound_nonneg : 0≤derivativeBound d s :=
  (Classical.choose_spec (WeakCutoff.exists_scalarGradient_bound
    (show ContDiff ℝ 1 (cutoff d s) from (cutoff d s).contDiff) (cutoff d s).hasCompactSupport)).1

theorem derivative_le (x : Domain) : ‖WeakCutoff.scalarGradient (cutoff d s) x‖≤derivativeBound d s :=
  (Classical.choose_spec (WeakCutoff.exists_scalarGradient_bound
    (show ContDiff ℝ 1 (cutoff d s) from (cutoff d s).contDiff) (cutoff d s).hasCompactSupport)).2 x

end
end YangMillsUniqueness.Geometry.NormalizedHodgeCutoff
