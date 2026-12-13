import YangMillsUniqueness.Spatial.SkewLieProjection
import YangMillsUniqueness.Spatial.ProjectedWeakNeumann

/-!
# The Euclidean ball Neumann solver in a skew matrix Lie algebra

The actual critical Sobolev and ordinary Poincare estimates supply the
domain analysis. Orthogonal projection commutation is proved from skewness
and closure under the matrix commutator. Thus Lie-algebra membership of
the forcing and coefficient arrays implies membership of both the unique
mean-zero weak solution and its genuine spatial gradient.

This does not identify the chosen subspace with the Lie algebra of a
particular compact group or construct a time-dependent gauge. Those
geometric identifications remain separate.
-/

namespace YangMillsUniqueness.Spatial.SkewLieNeumann
noncomputable section
open MeasureTheory Geometry Set Metric
open WeakCoulombAlignment WeakSobolevClosed WeakSobolevNeumann
open scoped ENNReal
set_option maxSynthPendingDepth 2

variable {rank : ℕ}

private instance finite_ball (x₀ : Domain) (R : ℝ) :
    IsFiniteMeasure (domainMeasure (ball x₀ R)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

/-- The unique mean-zero graph solution and its derivative stay in the
given actual skew matrix Lie algebra. No projection-commutation or
critical-domain-estimate hypothesis remains. -/
theorem exists_unique_graph_solution_ball (x₀ : Domain) {R : ℝ} (hR : 0 < R)
    (L : Submodule ℝ (MatrixFiber rank))
    (hbracket : ∀ u ∈ L, ∀ v ∈ L, ⁅u, v⁆ ∈ L)
    (hskew : ∀ u ∈ L, MatrixFiber.transpose u = -u)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball x₀ R)))
    (hsmall : 34 * (SmoothBallSobolev.smoothConstant : ℝ) * ‖a‖ < 1)
    (ha : ∀ᵐ x ∂domainMeasure (ball x₀ R), ∀ i, a x i ∈ L)
    (B : Lp (CoefficientFiber rank) 2 (domainMeasure (ball x₀ R)))
    (hB : ∀ᵐ x ∂domainMeasure (ball x₀ R), ∀ i, B x i ∈ L) :
    ∃! z : MeanZeroSpace (rank := rank) (ball x₀ R),
      (∀ w, form (ball x₀ R) (SmoothBallSobolev.strongCriticalBound_ball rank x₀ hR)
        (by positivity) a z w = -inner ℝ B (gradient (ball x₀ R) w)) ∧
      (∀ᵐ x ∂domainMeasure (ball x₀ R), value (ball x₀ R) z x ∈ L) ∧
      (∀ᵐ x ∂domainMeasure (ball x₀ R), ∀ i, gradient (ball x₀ R) z x i ∈ L) :=
  ProjectedWeakNeumann.exists_graph_solution_ball x₀ hR L
    (fun u hu v => SkewLieProjection.starProjection_commutator L hbracket hskew (a := u) hu v)
    a hsmall ha B hB

end
end YangMillsUniqueness.Spatial.SkewLieNeumann
