import YangMillsUniqueness.Gauge.ChartSobolevGauge
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Actual manifold coordinate changes supply the Sobolev chart theorem

For a smooth manifold modelled on Euclidean four-space, coordinate
changes and their inverse regularity come from the actual smooth atlas.
Small relatively compact windows, including a prescribed target-ball
condition, are constructed from open neighborhoods. The existing rough
Sobolev/gauge transport therefore applies to genuine manifold charts.
No volume form, bundle trivialization or Struwe solution is fabricated.
-/

namespace YangMillsUniqueness.Geometry.ManifoldSobolevChart
noncomputable section
open MeasureTheory Spatial Set Filter Metric
open WeakCoulombAlignment NonlinearChartMeasure
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold (modelWithCornersSelf ℝ Domain) (⊤ : ℕ∞) M]

def transition (p q : M) : OpenPartialHomeomorph Domain Domain :=
  (chartAt Domain p).symm.trans (chartAt Domain q)

theorem transition_smooth (p q : M) : ContDiffOn ℝ (⊤ : ℕ∞) (transition p q) (transition p q).source := by
  have h := (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ Domain)).compatible
    (chart_mem_atlas Domain p) (chart_mem_atlas Domain q)
  have hf := h.1
  change ContDiffOn ℝ (⊤ : ℕ∞) (transition p q)
    (id ⁻¹' (transition p q).source ∩ range (id : Domain → Domain)) at hf
  simpa only [preimage_id, range_id, inter_univ] using hf

theorem inverse_transition_smooth (p q : M) :
    ContDiffOn ℝ (⊤ : ℕ∞) (transition p q).symm (transition p q).target := by
  have h := (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ Domain)).compatible
    (chart_mem_atlas Domain p) (chart_mem_atlas Domain q)
  have hf := h.2
  change ContDiffOn ℝ (⊤ : ℕ∞) (transition p q).symm
    (id ⁻¹' (transition p q).target ∩ range (id : Domain → Domain)) at hf
  simpa only [preimage_id, range_id, inter_univ] using hf

def window (p q : M) (K U : Set Domain) (hK : IsCompact K) (hne : K.Nonempty)
    (hKS : K ⊆ (transition p q).source) (hU : IsOpen U) (hUK : U ⊆ K) : Window where
  chart := transition p q
  smooth := (transition_smooth p q).of_le (by simp)
  inverse_smooth := (inverse_transition_smooth p q).of_le (by simp)
  K := K
  compact := hK
  nonempty := hne
  compact_source := hKS
  U := U
  open_patch := hU
  patch_compact := hUK

/-- A coordinate point in an overlap has a genuine positive-radius
relatively compact chart window whose image stays in the given ball. -/
theorem exists_window_to_ball (p q : M) {x c : Domain} {r : ℝ}
    (hx : x ∈ (transition p q).source) (hb : transition p q x ∈ ball c r) :
    ∃ (w : Window) (s : ℝ), 0 < s ∧ w.chart = transition p q ∧ w.U = ball x s ∧
      w.K = closedBall x s ∧ w.image ⊆ ball c r := by
  have hnb : (transition p q).source ∩ (transition p q) ⁻¹' ball c r ∈ 𝓝 x :=
    inter_mem ((transition p q).open_source.mem_nhds hx)
      (((transition p q).continuousAt hx).preimage_mem_nhds (isOpen_ball.mem_nhds hb))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hnb
  let s := δ / 2
  have hs : 0 < s := half_pos hδ
  have hsmall : closedBall x s ⊆ ball x δ := closedBall_subset_ball (half_lt_self hδ)
  let w := window p q (closedBall x s) (ball x s) (isCompact_closedBall x s)
    ⟨x, mem_closedBall_self hs.le⟩ (fun y hy => (hsub (hsmall hy)).1) isOpen_ball ball_subset_closedBall
  refine ⟨w, s, hs, rfl, rfl, rfl, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hsub (hsmall (ball_subset_closedBall hy))).2

theorem weakGradient_transport {rank : ℕ} (p q : M) (K U : Set Domain)
    (hK : IsCompact K) (hne : K.Nonempty) (hKS : K ⊆ (transition p q).source)
    (hU : IsOpen U) (hUK : U ⊆ K) {c : Domain} {r : ℝ}
    (himage : transition p q '' U ⊆ ball c r) (hr : 0 < r)
    (u : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hD : WeakGradient (ball c r) u D) :
    WeakGradient U (fun x => u (point (transition p q) x))
      (fun x => NonlinearChartDifferential.action (fderiv ℝ (transition p q) x) (D (point (transition p q) x))) :=
  NonlinearChartSobolev.weakGradient_pull_raw (window p q K U hK hne hKS hU hUK) himage hr u D hD

end
end YangMillsUniqueness.Geometry.ManifoldSobolevChart
