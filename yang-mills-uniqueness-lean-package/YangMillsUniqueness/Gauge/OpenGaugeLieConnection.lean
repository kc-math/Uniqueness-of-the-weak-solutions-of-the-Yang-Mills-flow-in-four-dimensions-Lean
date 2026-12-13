import YangMillsUniqueness.Gauge.OpenInverseGauge

/-! Both actual affine gauge actions preserve the proper Lie algebra
at arbitrary L2 connections on an open domain. The logarithmic derivative
is proved tangent, including for the constructed inverse W1,2 gauge. -/

namespace YangMillsUniqueness.Gauge.OpenGaugeLieConnection
noncomputable section
open MeasureTheory Geometry Spatial Set Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain}

theorem transformed_mem_lie (G : ClosedMatrixGroup rank) (hU : IsOpen U)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : WeakGradient U S D) (hG : ∀ᵐ x ∂domainMeasure U, S x ∈ G.carrier)
    (hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hA : ∀ᵐ x ∂domainMeasure U, ∀ i, A x i ∈ G.lie) :
    ∀ᵐ x ∂domainMeasure U, ∀ i, OpenGaugeTestCovariance.transformedConnection S D hS A x i ∈ G.lie := by
  filter_upwards [OpenGaugeTestCovariance.transformedConnection_ae S D hS A,
    OpenGaugeTangency.logarithmicDerivative_mem_lie G hU S D hw hG,hG,hA] with x he hl hg ha
  intro i
  rw [he i]
  apply G.lie.add_mem (hl i)
  simpa only [ClosedMatrixGroup.conjugate,MatrixFiber.transpose_transpose] using
    G.conjugate_mem (G.transpose_mem hg) (ha i)

theorem preimage_mem_lie (G : ClosedMatrixGroup rank) (hU : IsOpen U)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : WeakGradient U S D) (hG : ∀ᵐ x ∂domainMeasure U, S x ∈ G.carrier)
    (hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hA : ∀ᵐ x ∂domainMeasure U, ∀ i, A x i ∈ G.lie) :
    ∀ᵐ x ∂domainMeasure U, ∀ i, OpenGaugeConnectionPreimage.connection S D hS A x i ∈ G.lie := by
  rw [← OpenInverseGauge.gauged_eq_preimage hU S D hw hS A]
  exact transformed_mem_lie G hU (FixedOrthogonalConjugationInverse.inverseValue S) (OpenInverseGauge.gradient D)
    (OpenInverseGauge.weakGradient S D hw) (OpenInverseGauge.inverse_mem_group G S hG)
    (FixedOrthogonalConjugationInverse.inverse_orthogonal S hS) A hA

end
end YangMillsUniqueness.Gauge.OpenGaugeLieConnection
