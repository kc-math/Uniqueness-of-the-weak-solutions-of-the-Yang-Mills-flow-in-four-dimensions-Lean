import YangMillsUniqueness.Spatial.BoundaryLayer
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Continuous Lp families from actual continuous data on a closed ball

Uniform continuity on the compact spatial ball and the genuine finite
measure Lp bound prove continuity of the supplied Lp classes. Their
identification with the actual functions is the only representative input.
-/

namespace YangMillsUniqueness.ContinuousBallLp

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

theorem continuous_of_ae_eq {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (c : Domain) (r : ℝ) (f : X → Domain → V)
    (hf : Continuous (fun z : X × closedBall c r => f z.1 z.2.val))
    (u : X → Lp V p (domainMeasure (ball c r)))
    (hu : ∀ t, u t =ᵐ[domainMeasure (ball c r)] f t) : Continuous u := by
  let F : X → C(closedBall c r, V) := fun t =>
    ⟨fun x => f t x.val, hf.comp (continuous_const.prodMk continuous_id)⟩
  have hF : Continuous F := ContinuousMap.continuous_of_continuous_uncurry F hf
  let K : ℝ := (measureUnivNNReal (domainMeasure (ball c r)) : ℝ)^(p.toReal)⁻¹
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun s => K*‖F s-F t‖) (𝓝 t) (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using ((hF.tendsto t).sub_const (F t)).norm.const_mul K
  apply squeeze_zero (fun s => norm_nonneg (u s-u t)) _ hlim
  intro s
  apply Lp.norm_le_of_ae_bound (norm_nonneg (F s-F t))
  filter_upwards [Lp.coeFn_sub (u s) (u t), hu s, hu t,
    self_mem_ae_restrict measurableSet_ball] with x hx hs ht hxU
  rw [hx]
  change ‖u s x-u t x‖ ≤ ‖F s-F t‖
  rw [hs, ht]
  exact (F s-F t).norm_coe_le_norm ⟨x, ball_subset_closedBall hxU⟩

end
end YangMillsUniqueness.ContinuousBallLp
