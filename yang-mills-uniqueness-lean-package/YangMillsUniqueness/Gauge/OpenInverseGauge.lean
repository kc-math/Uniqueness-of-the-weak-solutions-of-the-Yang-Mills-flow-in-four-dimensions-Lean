import YangMillsUniqueness.Gauge.OpenGaugeTangency
import YangMillsUniqueness.Gauge.OpenGaugeConnectionPreimage

/-! The actual transpose of an open-domain W1,2 proper-group gauge is
again W1,2 in the same group. Its constructed weak derivative identifies
the inverse affine connection with the genuine weak inverse-gauge action. -/

namespace YangMillsUniqueness.Gauge.OpenInverseGauge
noncomputable section
open MeasureTheory Geometry Spatial Set Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain}

def gradient (D : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  (mapCoefficientsCLM MatrixFiber.transposeL).compLpL 2 (domainMeasure U) D

theorem gradient_ae (D : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    ∀ᵐ x ∂domainMeasure U, ∀ i, gradient D x i=MatrixFiber.transpose (D x i) := by
  filter_upwards [(mapCoefficientsCLM MatrixFiber.transposeL).coeFn_compLpL D] with x hx
  intro i
  change gradient D x=_ at hx
  rw [hx]
  rfl

theorem weakGradient
    (S : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : WeakGradient U S D) :
    WeakGradient U (FixedOrthogonalConjugationInverse.inverseValue S) (gradient D) :=
  SmoothWeakGradient.weakGradient_congr (hw.map U MatrixFiber.transposeL)
    (FixedOrthogonalConjugationInverse.inverseValue_ae S).symm
    ((mapCoefficientsCLM MatrixFiber.transposeL).coeFn_compLpL D).symm

theorem inverse_mem_group (G : ClosedMatrixGroup rank)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (hG : ∀ᵐ x ∂domainMeasure U, S x ∈ G.carrier) :
    ∀ᵐ x ∂domainMeasure U, FixedOrthogonalConjugationInverse.inverseValue S x ∈ G.carrier := by
  filter_upwards [FixedOrthogonalConjugationInverse.inverseValue_ae S,hG] with x ht hg
  rw [ht]
  exact G.transpose_mem hg

theorem norm_gradient (D : Lp (CoefficientFiber rank) 2 (domainMeasure U)) : ‖gradient D‖=‖D‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [gradient_ae D] with x hx
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  rw [hx i,MatrixFiber.norm_transpose]

theorem gauged_eq_preimage (hU : IsOpen U)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : WeakGradient U S D) (hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    OpenGaugeTestCovariance.transformedConnection (FixedOrthogonalConjugationInverse.inverseValue S)
      (gradient D) (FixedOrthogonalConjugationInverse.inverse_orthogonal S hS) A =
      OpenGaugeConnectionPreimage.connection S D hS A := by
  apply Lp.ext
  filter_upwards [OpenGaugeTestCovariance.transformedConnection_ae
      (FixedOrthogonalConjugationInverse.inverseValue S) (gradient D)
      (FixedOrthogonalConjugationInverse.inverse_orthogonal S hS) A,
    OpenGaugeConnectionPreimage.connection_ae S D hS A,
    FixedOrthogonalConjugationInverse.inverseValue_ae S,gradient_ae D,
    OpenGaugeTangency.inverse_direction hU S D hw hS,hS] with x hg hp ht hd hi hs
  apply PiLp.ext
  intro i
  rw [hg i,hp i,ht,MatrixFiber.transpose_transpose,hd i]
  have he : S x*MatrixFiber.transpose (D x i)=-(D x i*MatrixFiber.transpose (S x)) := by
    calc
      _ = -((S x*MatrixFiber.transpose (S x))*(D x i*MatrixFiber.transpose (S x))) := by
        rw [hi i]
        simp only [mul_neg,mul_assoc]
      _ = _ := by rw [hs,one_mul]
  rw [he]
  abel

end
end YangMillsUniqueness.Gauge.OpenInverseGauge
