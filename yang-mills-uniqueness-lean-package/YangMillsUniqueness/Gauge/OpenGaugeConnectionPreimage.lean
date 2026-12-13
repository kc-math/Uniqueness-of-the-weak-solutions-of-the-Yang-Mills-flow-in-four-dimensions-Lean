import YangMillsUniqueness.Gauge.FixedOrthogonalConjugationInverse
import YangMillsUniqueness.Gauge.OpenGaugeTestCovariance

/-! Construct the actual inverse affine action on L2 connections. Its
pointwise formula, exact cancellation, continuity and energy bound are
proved from the measurable orthogonal gauge and its supplied L2 gradient. -/

namespace YangMillsUniqueness.Gauge.OpenGaugeConnectionPreimage
noncomputable section
open MeasureTheory Geometry Spatial Set Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain}
  (S : Lp (MatrixFiber rank) 2 (domainMeasure U))
  (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
  (hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1)

def connection (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  FixedOrthogonalConjugationInverse.coefficient S hS
    (A-OpenGaugeTestData.logarithmicDerivative S D hS)

theorem transformed_connection (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    OpenGaugeTestCovariance.transformedConnection S D hS (connection S D hS A)=A := by
  change OpenGaugeTestData.logarithmicDerivative S D hS+
    FixedOrthogonalConjugation.coefficient S hS
      (FixedOrthogonalConjugationInverse.coefficient S hS (A-OpenGaugeTestData.logarithmicDerivative S D hS))=A
  rw [FixedOrthogonalConjugationInverse.coefficient_cancel]
  abel

theorem connection_ae (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    ∀ᵐ x ∂domainMeasure U, ∀ i, connection S D hS A x i =
      S x*A x i*MatrixFiber.transpose (S x)-D x i*MatrixFiber.transpose (S x) := by
  filter_upwards [FixedOrthogonalConjugation.coefficient_ae
      (FixedOrthogonalConjugationInverse.inverseValue S)
      (FixedOrthogonalConjugationInverse.inverse_orthogonal S hS)
      (A-OpenGaugeTestData.logarithmicDerivative S D hS),
    FixedOrthogonalConjugationInverse.inverseValue_ae S,
    Lp.coeFn_sub A (OpenGaugeTestData.logarithmicDerivative S D hS),
    OpenGaugeTestData.logarithmicDerivative_ae S D hS,hS] with x hc ht hs hl ho
  change connection S D hS A x=_ at hc
  intro i
  rw [hc,ht,GaugeForcing.action_apply,MatrixFiber.transpose_transpose,hs]
  change S x*(A x i-OpenGaugeTestData.logarithmicDerivative S D hS x i)*MatrixFiber.transpose (S x)=_
  rw [hl i,mul_sub,sub_mul,← mul_assoc (S x) (MatrixFiber.transpose (S x)) (D x i),ho,one_mul]

theorem continuous_connection : Continuous (connection S D hS) :=
  (FixedOrthogonalConjugationInverse.continuous_coefficient S hS).comp (continuous_id.sub continuous_const)

theorem norm_connection_le (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    ‖connection S D hS A‖ ≤ ‖A‖+‖D‖ := by
  change ‖FixedOrthogonalConjugation.coefficient
    (FixedOrthogonalConjugationInverse.inverseValue S)
    (FixedOrthogonalConjugationInverse.inverse_orthogonal S hS)
    (A-OpenGaugeTestData.logarithmicDerivative S D hS)‖≤_
  rw [FixedOrthogonalConjugation.norm_coefficient]
  exact (norm_sub_le _ _).trans (by rw [OpenGaugeTestData.norm_logarithmicDerivative])

end
end YangMillsUniqueness.Gauge.OpenGaugeConnectionPreimage
