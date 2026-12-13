import YangMillsUniqueness.Spatial.SkewLieNeumann
import YangMillsUniqueness.Geometry.ClosedMatrixLie

/-!
# Actual closed-group Lie algebra in the weak ball Neumann solver

The skew and bracket-closure hypotheses are discharged by the Lie algebra
constructed from the given closed orthogonal group. Coefficient and
forcing membership remain the natural data hypotheses, with the same
proved Euclidean Sobolev smallness threshold as the existing solver.
-/

namespace YangMillsUniqueness.Spatial.ClosedGroupNeumann

noncomputable section
open MeasureTheory Geometry Set Metric
open WeakCoulombAlignment WeakSobolevClosed WeakSobolevNeumann
open scoped ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {rank : ℕ}
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

theorem exists_unique_graph_solution_ball (c : Domain) {r : ℝ} (hr : 0 < r)
    (G : ClosedMatrixGroup rank)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (hsmall : 34*(SmoothBallSobolev.smoothConstant : ℝ)*‖a‖ < 1)
    (ha : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, a x i ∈ G.lie)
    (B : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hB : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, B x i ∈ G.lie) :
    ∃! z : MeanZeroSpace (rank := rank) (ball c r),
      (∀ w, form (ball c r) (SmoothBallSobolev.strongCriticalBound_ball rank c hr)
        (by positivity) a z w = -inner ℝ B (gradient (ball c r) w)) ∧
      (∀ᵐ x ∂domainMeasure (ball c r), value (ball c r) z x ∈ G.lie) ∧
      (∀ᵐ x ∂domainMeasure (ball c r), ∀ i, gradient (ball c r) z x i ∈ G.lie) :=
  SkewLieNeumann.exists_unique_graph_solution_ball c hr G.lie
    (fun _ hX _ hY => G.bracket_mem hX hY) (fun _ hX => G.lie_skew hX) a hsmall ha B hB

end
end YangMillsUniqueness.Spatial.ClosedGroupNeumann
