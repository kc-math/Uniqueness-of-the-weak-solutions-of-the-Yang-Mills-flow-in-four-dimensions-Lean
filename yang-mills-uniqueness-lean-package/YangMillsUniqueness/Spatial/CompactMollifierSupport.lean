import YangMillsUniqueness.Spatial.LpMollification
import Mathlib.Topology.MetricSpace.Thickening

/-! Compact support of the actual smooth convolutions follows from
almost-everywhere support of the original L2 class. Shrinking normalized
bumps eventually preserve every prescribed open neighborhood of that
compact support. No pointwise support property of an Lp representative
or supplied compactly supported approximating sequence is assumed. -/

namespace YangMillsUniqueness.Spatial.CompactMollifierSupport
noncomputable section
open MeasureTheory Geometry Set Function Filter Metric WeakCoulombAlignment
open scoped ContDiff Topology ENNReal Pointwise
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
variable {rank : ℕ} (φ : ContDiffBump (0 : Domain))
  (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
  {K : Set Domain} (hq : ∀ᵐ x ∂volume, x∉K → q x=0)

include hq

theorem smooth_eq_indicator : WeakDerivativeConvolution.smooth (φ.normed volume) q=
    WeakDerivativeConvolution.smooth (φ.normed volume) (K.indicator q) := by
  classical
  funext x
  apply integral_congr_ae
  filter_upwards [hq] with y hy
  by_cases hyK : y∈K
  · rw [indicator_of_mem hyK]
  · rw [indicator_of_notMem hyK,hy hyK]

theorem support_subset : support (WeakDerivativeConvolution.smooth (φ.normed volume) q)⊆
    K+closedBall (0 : Domain) φ.rOut := by
  classical
  rw [smooth_eq_indicator φ q hq]
  apply (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ).flip).trans
  apply Set.add_subset_add
  · intro x hx
    by_contra hn
    exact hx (indicator_of_notMem hn _)
  · rw [φ.support_normed_eq]
    exact ball_subset_closedBall

theorem tsupport_subset (hK : IsCompact K) :
    tsupport (WeakDerivativeConvolution.smooth (φ.normed volume) q)⊆K+closedBall (0 : Domain) φ.rOut :=
  closure_minimal (support_subset φ q hq) (hK.add (isCompact_closedBall _ _)).isClosed

theorem compact_support (hK : IsCompact K) :
    HasCompactSupport (WeakDerivativeConvolution.smooth (φ.normed volume) q) :=
  (hK.add (isCompact_closedBall _ _)).of_isClosed_subset (isClosed_tsupport _) (tsupport_subset φ q hq hK)

omit φ in
theorem eventually_support_subset {U : Set Domain} (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U) :
    ∀ᶠ n in atTop, tsupport (WeakDerivativeConvolution.smooth
      ((LpMollification.shrinkingBump n).normed volume) q)⊆U := by
  obtain ⟨δ,hδ,hinside⟩ := hK.exists_thickening_subset_open hU hKU
  filter_upwards [LpMollification.shrinkingBump_radius_tendsto.eventually_lt_const hδ] with n hn
  apply (tsupport_subset (LpMollification.shrinkingBump n) q hq hK).trans
  rintro x ⟨a,ha,b,hb,rfl⟩
  apply hinside
  apply ball_subset_thickening ha δ
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
  exact (show ‖b‖≤(LpMollification.shrinkingBump n).rOut by
    simpa only [mem_closedBall,dist_zero_right] using hb).trans_lt hn

end
end YangMillsUniqueness.Spatial.CompactMollifierSupport
