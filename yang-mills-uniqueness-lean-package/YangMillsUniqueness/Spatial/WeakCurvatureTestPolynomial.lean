import YangMillsUniqueness.Spatial.CurvatureScalarTestForms
import YangMillsUniqueness.Analysis.BilinearPolynomialPrimitive

/-! The genuine weak curl-plus-commutator equation identifies tested
curvature with an actual continuous linear-plus-bilinear polynomial in
the L2 connection. All spatial integrals are separately integrable. -/

namespace YangMillsUniqueness.Spatial.WeakCurvatureTestPolynomial
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment HilbertCurvature CurvatureScalarTestForms
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (b : Domain) (r : ℝ) (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
local notation "μ" => domainMeasure (ball b r)

include hφ in
theorem derivative_continuous (i : Fin 4) : Continuous (fun x => testDerivative φ x i) :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

def linear (i j : Fin 4) : Lp (CoefficientFiber rank) 2 μ →L[ℝ] MatrixFiber rank :=
  oneTest b r (fun x => testDerivative φ x j) (derivative_continuous φ hφ j) i-
    oneTest b r (fun x => testDerivative φ x i) (derivative_continuous φ hφ i) j

theorem linear_apply (i j : Fin 4) (A : Lp (CoefficientFiber rank) 2 μ) :
    linear b r φ hφ i j A=(∫ x,testDerivative φ x j • A x i ∂μ)-(∫ x,testDerivative φ x i • A x j ∂μ) := by
  rw [linear,sub_apply,oneTest_apply,oneTest_apply]

def polynomial (i j : Fin 4) : Lp (CoefficientFiber rank) 2 μ → MatrixFiber rank :=
  BilinearPolynomialPrimitive.polynomial (linear b r φ hφ i j) (quadratic b r φ hφ.continuous i j)

theorem continuous_polynomial (i j : Fin 4) : Continuous (polynomial (rank := rank) b r φ hφ i j) :=
  BilinearPolynomialPrimitive.continuous_polynomial _ _

theorem tested_eq (i j : Fin 4) (A : Lp (CoefficientFiber rank) 2 μ) (F : Lp (TensorFiber rank) 2 μ)
    (hF : WeakExterior.WeakCurvature (ball b r) A F) (hc : HasCompactSupport φ) (hs : tsupport φ⊆ball b r) :
    curvatureTest b r φ hφ.continuous i j F=polynomial b r φ hφ i j A := by
  obtain ⟨_hi,_hj,_hk,he⟩ := hF φ hφ hc hs i j
  have hFi := curvatureTest_integrable b r φ hφ.continuous i j F
  have hBi := quadratic_integrable b r φ hφ.continuous i j A A
  simp only [PiLp.sub_apply,HilbertCurvature.bracketFiber,PiLp.toLp_apply,smul_sub] at he
  rw [integral_sub hFi hBi] at he
  rw [curvatureTest_apply,polynomial,BilinearPolynomialPrimitive.polynomial,linear_apply,quadratic_apply]
  apply sub_eq_zero.mp
  calc
    _ = ((∫ x,testDerivative φ x i • A x j ∂μ)-(∫ x,testDerivative φ x j • A x i ∂μ))+
        ((∫ x,φ x • F x i j ∂μ)-(∫ x,φ x • ⁅A x i,A x j⁆ ∂μ)) := by abel
    _ = 0 := by rw [he,neg_add_cancel]

end
end YangMillsUniqueness.Spatial.WeakCurvatureTestPolynomial
