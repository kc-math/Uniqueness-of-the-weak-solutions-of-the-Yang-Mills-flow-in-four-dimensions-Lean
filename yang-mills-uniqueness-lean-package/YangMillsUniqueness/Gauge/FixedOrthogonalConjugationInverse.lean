import YangMillsUniqueness.Gauge.FixedOrthogonalConjugation
import YangMillsUniqueness.Geometry.ClosedMatrixGroup

/-! The actual L2 transpose gauge reverses the fixed orthogonal action
on coefficients and curvature tensors. No inverse-map datum is supplied. -/

namespace YangMillsUniqueness.Gauge.FixedOrthogonalConjugationInverse
noncomputable section
open MeasureTheory Geometry Spatial Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {rank : ℕ}

def inverseValue (S : Lp (MatrixFiber rank) 2 μ) : Lp (MatrixFiber rank) 2 μ :=
  MatrixFiber.transposeL.compLpL 2 μ S

theorem inverseValue_ae (S : Lp (MatrixFiber rank) 2 μ) :
    inverseValue S =ᵐ[μ] fun x => MatrixFiber.transpose (S x) :=
  MatrixFiber.transposeL.coeFn_compLpL S

theorem inverse_orthogonal (S : Lp (MatrixFiber rank) 2 μ)
    (hS : ∀ᵐ x ∂μ, S x*MatrixFiber.transpose (S x)=1) :
    ∀ᵐ x ∂μ, inverseValue S x*MatrixFiber.transpose (inverseValue S x)=1 := by
  filter_upwards [inverseValue_ae S,hS] with x ht hs
  rw [ht,MatrixFiber.transpose_transpose]
  exact (ClosedMatrixGroup.fullOrthogonal rank).left_inverse hs

theorem raw_cancel {S : MatrixFiber rank} (hS : S*MatrixFiber.transpose S=1) (a : MatrixFiber rank) :
    MatrixFiber.transpose S*(MatrixFiber.transpose (MatrixFiber.transpose S)*a*MatrixFiber.transpose S)*S=a := by
  have ht := (ClosedMatrixGroup.fullOrthogonal rank).left_inverse hS
  rw [MatrixFiber.transpose_transpose]
  calc
    _ = (MatrixFiber.transpose S*S)*a*(MatrixFiber.transpose S*S) := by simp only [mul_assoc]
    _ = a := by rw [ht,one_mul,mul_one]

variable (S : Lp (MatrixFiber rank) 2 μ)
  (hS : ∀ᵐ x ∂μ, S x*MatrixFiber.transpose (S x)=1)

def coefficient (a : Lp (CoefficientFiber rank) 2 μ) : Lp (CoefficientFiber rank) 2 μ :=
  FixedOrthogonalConjugation.coefficient (inverseValue S) (inverse_orthogonal S hS) a

def tensor (F : Lp (HilbertCurvature.TensorFiber rank) 2 μ) : Lp (HilbertCurvature.TensorFiber rank) 2 μ :=
  TensorCurvatureTransfer.conjugate (inverseValue S) F (inverse_orthogonal S hS)

theorem coefficient_cancel (a : Lp (CoefficientFiber rank) 2 μ) :
    FixedOrthogonalConjugation.coefficient S hS (coefficient S hS a)=a := by
  apply Lp.ext
  filter_upwards [FixedOrthogonalConjugation.coefficient_ae S hS (coefficient S hS a),
    FixedOrthogonalConjugation.coefficient_ae (inverseValue S) (inverse_orthogonal S hS) a,
    inverseValue_ae S,hS] with x ho hi ht hs
  change coefficient S hS a x=_ at hi
  rw [ho,hi,ht]
  apply PiLp.ext
  intro i
  simp only [GaugeForcing.action_apply]
  exact raw_cancel hs _

theorem tensor_cancel (F : Lp (HilbertCurvature.TensorFiber rank) 2 μ) :
    TensorCurvatureTransfer.conjugate S (tensor S hS F) hS=F := by
  apply Lp.ext
  filter_upwards [TensorCurvatureTransfer.conjugate_ae S (tensor S hS F) hS,
    TensorCurvatureTransfer.conjugate_ae (inverseValue S) F (inverse_orthogonal S hS),
    inverseValue_ae S,hS] with x ho hi ht hs
  change tensor S hS F x=_ at hi
  rw [ho,hi,ht]
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  simp only [TensorCurvatureTransfer.action_apply]
  exact raw_cancel hs _

theorem continuous_coefficient : Continuous (coefficient S hS) :=
  (FixedOrthogonalConjugation.coefficientL (inverseValue S) (inverse_orthogonal S hS)).continuous

theorem continuous_tensor : Continuous (tensor S hS) :=
  (FixedOrthogonalConjugation.tensorL (inverseValue S) (inverse_orthogonal S hS)).continuous

end
end YangMillsUniqueness.Gauge.FixedOrthogonalConjugationInverse
