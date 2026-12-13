import YangMillsUniqueness.Analysis.TimeSobolevGraph
import YangMillsUniqueness.Analysis.DiscreteVelocityLimit

/-!
# Finite step fields in the actual spatial Sobolev graph

Cumulative sums reuse the existing literal step-velocity construction and
its exact energy identity. Every graph increment is an actual spatial
weak pair. Thus values and gradients form one genuine Bochner L2 field,
with pointwise cell formulas, full weak derivatives and exact energy.
-/

namespace YangMillsUniqueness.DiscreteSobolevField

noncomputable section
open MeasureTheory Geometry Spatial Set Filter WithLp
open WeakCoulombAlignment WeakSobolevClosed
open scoped Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (U : Set Domain)

def nodes (Z : ℕ → Ambient (rank := rank) U) (n : ℕ) : Ambient (rank := rank) U := ∑ j ∈ Finset.range n, Z j

theorem nodes_succ_sub (Z : ℕ → Ambient (rank := rank) U) (j : ℕ) : nodes U Z (j+1)-nodes U Z j = Z j := by
  simp only [nodes, Finset.sum_range_succ, add_sub_cancel_left]

def field (time : ℕ → ℝ) (Z : ℕ → Ambient (rank := rank) U) (n : ℕ) :
    Lp (Ambient (rank := rank) U) 2 (volume : Measure ℝ) := DiscreteVelocityLimit.velocityLp time (nodes U Z) n

theorem nodeVelocity_eq (time : ℕ → ℝ) (Z : ℕ → Ambient (rank := rank) U) (j : ℕ) :
    DiscreteInterpolation.nodeVelocity time (nodes U Z) j = (time (j+1)-time j)⁻¹ • Z j := by
  rw [DiscreteInterpolation.nodeVelocity, nodes_succ_sub]

theorem norm_sq (time : ℕ → ℝ) (Z : ℕ → Ambient (rank := rank) U) (n : ℕ) (htime : StrictMono time) :
    ‖field U time Z n‖^2 = ∑ j ∈ Finset.range n, ‖Z j‖^2/(time (j+1)-time j) := by
  rw [field, DiscreteVelocityLimit.velocityLp_norm_sq time (nodes U Z) n htime]
  simp only [nodes_succ_sub]

variable [IsFiniteMeasure (domainMeasure U)]

theorem mem_weakGraph (time : ℕ → ℝ) (Z : ℕ → Ambient (rank := rank) U) (n : ℕ)
    (hZ : ∀ j < n, Z j ∈ weakGraph U) : ∀ᵐ t, field U time Z n t ∈ weakGraph U := by
  filter_upwards [DiscreteVelocityLimit.velocityLp_ae time (nodes U Z) n] with t ht
  change DiscreteVelocityLimit.velocityLp time (nodes U Z) n t ∈ weakGraph U
  rw [ht]
  apply (weakGraph U).sum_mem
  intro j hj
  by_cases hc : t ∈ Ioc (time j) (time (j+1))
  · rw [indicator_of_mem hc, nodeVelocity_eq]
    exact (weakGraph U).smul_mem _ (hZ j (Finset.mem_range.mp hj))
  · rw [indicator_of_notMem hc]
    exact (weakGraph U).zero_mem

theorem weakGradient (time : ℕ → ℝ) (Z : ℕ → Ambient (rank := rank) U) (n : ℕ)
    (hZ : ∀ j < n, Z j ∈ weakGraph U) :
    ∀ᵐ t, WeakGradient U (TimeSobolevGraph.value U volume (field U time Z n) t)
      (TimeSobolevGraph.gradient U volume (field U time Z n) t) :=
  TimeSobolevGraph.weakGradient_of_mem U volume (field U time Z n) (mem_weakGraph U time Z n hZ)

omit [IsFiniteMeasure (domainMeasure U)] in
theorem value_on_cells (time : ℕ → ℝ) (Z : ℕ → Ambient (rank := rank) U) (n : ℕ) (htime : StrictMono time) :
    ∀ᵐ t, ∀ j < n, t ∈ Ioc (time j) (time (j+1)) →
      TimeSobolevGraph.value U volume (field U time Z n) t = (time (j+1)-time j)⁻¹ • (Z j).fst := by
  filter_upwards [TimeSobolevGraph.value_ae U volume (field U time Z n),
    DiscreteVelocityLimit.velocityLp_ae time (nodes U Z) n] with t hp ht
  intro j hj hc
  rw [hp]
  change (DiscreteVelocityLimit.velocityLp time (nodes U Z) n t).fst = _
  rw [ht, DiscreteInterpolation.stepVelocity_on_segment time (nodes U Z) n htime hj hc, nodeVelocity_eq]
  rfl

omit [IsFiniteMeasure (domainMeasure U)] in
theorem value_outside (time : ℕ → ℝ) (Z : ℕ → Ambient (rank := rank) U) (n : ℕ) (htime : StrictMono time) :
    ∀ᵐ t, t ∉ Ioc (time 0) (time n) → TimeSobolevGraph.value U volume (field U time Z n) t = 0 := by
  filter_upwards [TimeSobolevGraph.value_ae U volume (field U time Z n),
    DiscreteVelocityLimit.velocityLp_ae time (nodes U Z) n] with t hp ht
  intro hc
  rw [hp]
  change (DiscreteVelocityLimit.velocityLp time (nodes U Z) n t).fst = _
  rw [ht, DiscreteInterpolation.stepVelocity_eq_zero_outside time (nodes U Z) n htime hc]
  rfl

end
end YangMillsUniqueness.DiscreteSobolevField
