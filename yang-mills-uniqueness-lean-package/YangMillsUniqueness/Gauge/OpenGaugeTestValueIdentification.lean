import YangMillsUniqueness.Gauge.OpenGaugeCovariantTests
import YangMillsUniqueness.Gauge.FixedOrthogonalConjugation
import YangMillsUniqueness.Analysis.FiniteMeasureTop

/-! Identify the assembled weak test with the actual L2 image of its
original bounded representative. These equalities connect the constructed
W1,2 test data to the continuous orthogonal conjugation operator. -/

namespace YangMillsUniqueness.Gauge.OpenGaugeTestValueIdentification
noncomputable section
open MeasureTheory Geometry Spatial Set Filter
open WeakCoulombAlignment
open scoped ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]

theorem assembled_eq
    (S : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1)
    (q : Fin 4 → Lp (MatrixFiber rank) 2 (domainMeasure U))
    (χ P : Lp (CoefficientFiber rank) ∞ (domainMeasure U))
    (f : Domain → CoefficientFiber rank)
    (hχq : χ =ᵐ[domainMeasure U] HilbertArrayLp.assemble (domainMeasure U) 2 q)
    (hχ : χ =ᵐ[domainMeasure U] fun x => GaugeForcing.action (S x) (S x) (f x))
    (hP : P =ᵐ[domainMeasure U] f) :
    HilbertArrayLp.assemble (domainMeasure U) 2 q =
      FixedOrthogonalConjugation.coefficient S hS (FiniteMeasureTop.lower (domainMeasure U) 2 P) := by
  apply Lp.ext
  filter_upwards [hχq,hχ,hP,FiniteMeasureTop.lower_ae (domainMeasure U) 2 P,
    FixedOrthogonalConjugation.coefficient_ae S hS (FiniteMeasureTop.lower (domainMeasure U) 2 P)]
    with x hq hc hp hl ha
  rw [← hq,ha,hl,hp,hc]

theorem lower_eq_assembled
    (q : Fin 4 → Lp (MatrixFiber rank) 2 (domainMeasure U))
    (χ : Lp (CoefficientFiber rank) ∞ (domainMeasure U))
    (hχ : χ =ᵐ[domainMeasure U] HilbertArrayLp.assemble (domainMeasure U) 2 q) :
    FiniteMeasureTop.lower (domainMeasure U) 2 χ = HilbertArrayLp.assemble (domainMeasure U) 2 q :=
  Lp.ext ((FiniteMeasureTop.lower_ae (domainMeasure U) 2 χ).trans hχ)

end
end YangMillsUniqueness.Gauge.OpenGaugeTestValueIdentification
