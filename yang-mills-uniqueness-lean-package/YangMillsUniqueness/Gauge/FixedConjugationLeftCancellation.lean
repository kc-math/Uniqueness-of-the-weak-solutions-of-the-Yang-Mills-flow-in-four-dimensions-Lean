import YangMillsUniqueness.Gauge.FixedOrthogonalConjugationInverse

/-! Both actual inverse-conjugation directions cancel on the same L2
coefficient and tensor classes. This complements the existing right
inverse and identifies physical fields from transformed fields. -/

namespace YangMillsUniqueness.Gauge.FixedConjugationLeftCancellation
noncomputable section
open MeasureTheory Geometry Spatial Filter
open scoped ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {rank : ℕ}

private theorem raw {s : MatrixFiber rank} (hs : s*MatrixFiber.transpose s=1) (a : MatrixFiber rank) :
    s*(MatrixFiber.transpose s*a*s)*MatrixFiber.transpose s=a := by
  calc
    _ = (s*MatrixFiber.transpose s)*a*(s*MatrixFiber.transpose s) := by simp only [mul_assoc]
    _ = a := by rw [hs,one_mul,mul_one]

theorem inverse_inverse (S : Lp (MatrixFiber rank) 2 μ) :
    FixedOrthogonalConjugationInverse.inverseValue (FixedOrthogonalConjugationInverse.inverseValue S)=S := by
  apply Lp.ext
  filter_upwards [FixedOrthogonalConjugationInverse.inverseValue_ae
    (FixedOrthogonalConjugationInverse.inverseValue S),FixedOrthogonalConjugationInverse.inverseValue_ae S] with x ho hi
  rw [ho,hi,MatrixFiber.transpose_transpose]

variable (S : Lp (MatrixFiber rank) 2 μ)
  (hS : ∀ᵐ x ∂μ, S x*MatrixFiber.transpose (S x)=1)

theorem coefficient_cancel (A : Lp (CoefficientFiber rank) 2 μ) :
    FixedOrthogonalConjugationInverse.coefficient S hS (FixedOrthogonalConjugation.coefficient S hS A)=A := by
  apply Lp.ext
  filter_upwards [FixedOrthogonalConjugation.coefficient_ae
      (FixedOrthogonalConjugationInverse.inverseValue S) (FixedOrthogonalConjugationInverse.inverse_orthogonal S hS)
      (FixedOrthogonalConjugation.coefficient S hS A),
    FixedOrthogonalConjugation.coefficient_ae S hS A,FixedOrthogonalConjugationInverse.inverseValue_ae S,hS]
      with x ho hi ht hs
  change FixedOrthogonalConjugationInverse.coefficient S hS (FixedOrthogonalConjugation.coefficient S hS A) x=_ at ho
  rw [ho,hi,ht]
  apply PiLp.ext
  intro j
  simp only [GaugeForcing.action_apply,MatrixFiber.transpose_transpose]
  exact raw hs _

theorem tensor_cancel (F : Lp (HilbertCurvature.TensorFiber rank) 2 μ) :
    FixedOrthogonalConjugationInverse.tensor S hS (TensorCurvatureTransfer.conjugate S F hS)=F := by
  apply Lp.ext
  filter_upwards [TensorCurvatureTransfer.conjugate_ae
      (FixedOrthogonalConjugationInverse.inverseValue S) (TensorCurvatureTransfer.conjugate S F hS)
      (FixedOrthogonalConjugationInverse.inverse_orthogonal S hS),
    TensorCurvatureTransfer.conjugate_ae S F hS,FixedOrthogonalConjugationInverse.inverseValue_ae S,hS]
      with x ho hi ht hs
  change FixedOrthogonalConjugationInverse.tensor S hS (TensorCurvatureTransfer.conjugate S F hS) x=_ at ho
  rw [ho,hi,ht]
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro k
  simp only [TensorCurvatureTransfer.action_apply,MatrixFiber.transpose_transpose]
  exact raw hs _

end
end YangMillsUniqueness.Gauge.FixedConjugationLeftCancellation
