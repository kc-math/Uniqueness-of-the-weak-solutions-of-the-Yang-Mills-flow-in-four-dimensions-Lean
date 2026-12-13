import YangMillsUniqueness.Spatial.WeakBallPoincare

/-!
# The weak Neumann solver on an actual Euclidean ball

The ordinary-mean L2 Poincare inequality is now supplied by its proved
weak-ball theorem, with constant `8 * R`. It is no longer an input to the
solver. The critical L4 embedding remains an explicit domain hypothesis;
this file does not claim that embedding has already been established.

The Hilbert domain is the actual closed graph of distributional gradients,
with zero Bochner mean. The coefficient commutator and all weak pairings
are the actual spatial Lp operations from the existing solver.
-/

namespace YangMillsUniqueness.Spatial.BallWeakNeumann

noncomputable section
open MeasureTheory Geometry Set Metric
open WeakCoulombAlignment WeakSobolevClosed WeakSobolevNeumann
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2

variable {rank : ℕ}

private instance finite_ball (x₀ : Domain) (R : ℝ) :
    IsFiniteMeasure (domainMeasure (ball x₀ R)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

/-- The actual ball weak form is coercive using the proved L2 Poincare
constant. The critical L4 bound and coefficient smallness remain explicit. -/
theorem ball_form_isCoercive (x₀ : Domain) {R C : ℝ} (hR : 0 < R)
    (hPS : StrongCriticalBound (rank := rank) (ball x₀ R) C) (hC : 0 ≤ C)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball x₀ R)))
    (hsmall : 2 * C * ‖a‖ < 1) :
    IsCoercive (E := MeanZeroSpace (rank := rank) (ball x₀ R))
      (form (ball x₀ R) hPS hC a) :=
  form_isCoercive (ball x₀ R) (WeakBallPoincare.meanZeroPoincare_ball x₀ hR)
    (by positivity) hPS hC a hsmall

/-- A unique actual weak-Sobolev graph solution on the ball. No ordinary
Poincare hypothesis is supplied by the caller. -/
theorem exists_unique_graph_solution (x₀ : Domain) {R C : ℝ} (hR : 0 < R)
    (hPS : StrongCriticalBound (rank := rank) (ball x₀ R) C) (hC : 0 ≤ C)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball x₀ R)))
    (hsmall : 2 * C * ‖a‖ < 1)
    (B : Lp (CoefficientFiber rank) 2 (domainMeasure (ball x₀ R))) :
    ∃! z : MeanZeroSpace (rank := rank) (ball x₀ R),
      ∀ w, form (ball x₀ R) hPS hC a z w = -inner ℝ B (gradient (ball x₀ R) w) :=
  exists_graph_solution (ball x₀ R) (WeakBallPoincare.meanZeroPoincare_ball x₀ hR)
    (by positivity) hPS hC a hsmall B

/-- The actual matrix field and its weak gradient solve the Neumann
variational equation on the ball, with both derivative and value bounds.
Only the critical L4 embedding remains as a domain estimate hypothesis. -/
theorem exists_weakNeumann_solution (x₀ : Domain) {R C : ℝ} (hR : 0 < R)
    (hPS : StrongCriticalBound (rank := rank) (ball x₀ R) C) (hC : 0 ≤ C)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball x₀ R)))
    (hsmall : 2 * C * ‖a‖ < 1)
    (B : Lp (CoefficientFiber rank) 2 (domainMeasure (ball x₀ R))) :
    ∃ (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R)))
      (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball x₀ R))),
      WeakGradient (ball x₀ R) q D ∧
      (∫ x, q x ∂domainMeasure (ball x₀ R)) = 0 ∧
      MemLp q 4 (domainMeasure (ball x₀ R)) ∧
      ‖D‖ ≤ ‖B‖ / (1 - 2 * C * ‖a‖) ∧
      ‖q‖ ≤ 8 * R * (‖B‖ / (1 - 2 * C * ‖a‖)) ∧
      ∀ (φ : Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R)))
        (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball x₀ R))),
        WeakGradient (ball x₀ R) φ E →
        (∫ x, φ x ∂domainMeasure (ball x₀ R)) = 0 →
          (∫ x, inner ℝ (D x) (E x) ∂domainMeasure (ball x₀ R)) +
            (∫ x, inner ℝ (WeakNeumannSolver.coefficientBracket (a x) (q x)) (E x)
              ∂domainMeasure (ball x₀ R)) =
            -(∫ x, inner ℝ (B x) (E x) ∂domainMeasure (ball x₀ R)) := by
  have hP := WeakBallPoincare.meanZeroPoincare_ball (rank := rank) x₀ hR
  obtain ⟨q, D, hweak, hmean, hfour, hD, heq⟩ :=
    WeakSobolevNeumann.exists_weakNeumann_solution (ball x₀ R) hP (by positivity)
      hPS hC a hsmall B
  refine ⟨q, D, hweak, hmean, hfour, hD, ?_, heq⟩
  exact (hP q D hweak hmean).trans (mul_le_mul_of_nonneg_left hD (by positivity))

end
end YangMillsUniqueness.Spatial.BallWeakNeumann
