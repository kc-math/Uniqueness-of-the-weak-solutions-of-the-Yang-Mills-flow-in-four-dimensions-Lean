import YangMillsUniqueness.Gauge.SobolevCurvatureCovariance
import YangMillsUniqueness.Spatial.WeakOrthogonalProduct

/-!
# Exact composition of actual weak orthogonal gauge actions

The constructed W1,2 product gauge acts by composition on arbitrary
L2 connection forms. The corresponding actual L2 curvature conjugates
also compose. The first identity is algebraic, while actual W1,2
regularity of the product is supplied by WeakOrthogonalProduct.
-/

namespace YangMillsUniqueness.Gauge.WeakGaugeComposition

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}

private theorem composition_algebra {K : Type*} [Ring K]
    (r s t u d e A : K) (htr : t*r = 1) :
    u*e+u*(t*d+t*A*r)*s = (u*t)*(d*s+r*e)+(u*t)*A*(r*s) := by
  have hc (z : K) : t*(r*z) = z := by rw [← mul_assoc, htr, one_mul]
  simp only [mul_add, add_mul, mul_assoc, hc]
  abel

variable (R S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (hR : ∀ᵐ x ∂domainMeasure (ball c r), R x*MatrixFiber.transpose (R x) = 1)
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x*MatrixFiber.transpose (S x) = 1)

theorem gauged_compose
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (D E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    SobolevConnectionGauge.gauged (SobolevConnectionGauge.gauged A R D hR) S E hS =
      SobolevConnectionGauge.gauged A (WeakOrthogonalProduct.value R S hS)
        (WeakOrthogonalProduct.gradient R S hR hS D E) (WeakOrthogonalProduct.orthogonal R S hR hS) := by
  apply Lp.ext
  filter_upwards [SobolevConnectionGauge.gauged_ae A R D hR,
    SobolevConnectionGauge.gauged_ae (SobolevConnectionGauge.gauged A R D hR) S E hS,
    SobolevConnectionGauge.gauged_ae A (WeakOrthogonalProduct.value R S hS)
      (WeakOrthogonalProduct.gradient R S hR hS D E) (WeakOrthogonalProduct.orthogonal R S hR hS),
    WeakOrthogonalProduct.value_ae R S hS, WeakOrthogonalProduct.gradient_ae R S hR hS D E, hR]
    with x hi ho ht hv hd hr
  ext i
  rw [ho i, hi i, ht i, hv, hd i, MatrixFiber.transpose_mul]
  have hleft : MatrixFiber.transpose (R x)*R x = 1 := by
    simpa only [MatrixFiber.transpose_transpose] using GaugeGradientBound.transpose_orthogonal (R x) hr
  exact composition_algebra (R x) (S x) (MatrixFiber.transpose (R x)) (MatrixFiber.transpose (S x))
    (D x i) (E x i) (A x i) hleft

theorem conjugate_compose (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r))) :
    TensorCurvatureTransfer.conjugate S (TensorCurvatureTransfer.conjugate R F hR) hS =
      TensorCurvatureTransfer.conjugate (WeakOrthogonalProduct.value R S hS) F
        (WeakOrthogonalProduct.orthogonal R S hR hS) := by
  apply Lp.ext
  filter_upwards [TensorCurvatureTransfer.conjugate_ae S (TensorCurvatureTransfer.conjugate R F hR) hS,
    TensorCurvatureTransfer.conjugate_ae R F hR,
    TensorCurvatureTransfer.conjugate_ae (WeakOrthogonalProduct.value R S hS) F
      (WeakOrthogonalProduct.orthogonal R S hR hS), WeakOrthogonalProduct.value_ae R S hS]
      with x ho hi ht hv
  rw [ho, hi, ht, hv]
  ext i j
  simp only [TensorCurvatureTransfer.action_apply, MatrixFiber.transpose_mul]
  noncomm_ring


include hR in
theorem inverse_orthogonal : ∀ᵐ x ∂domainMeasure (ball c r),
    WeakOrthogonalTangent.transposeValue R x*
      MatrixFiber.transpose (WeakOrthogonalTangent.transposeValue R x) = 1 := by
  filter_upwards [WeakOrthogonalTangent.transposeValue_ae R, hR] with x hx ho
  rw [hx]
  exact GaugeGradientBound.transpose_orthogonal (R x) ho

private theorem inverse_algebra {K : Type*} [Ring K] (s t d A : K) (hst : s*t = 1) :
    s*(-(t*d*t))+s*(t*d+t*A*s)*t = A := by
  have hc (z : K) : s*(t*z) = z := by rw [← mul_assoc, hst, one_mul]
  simp only [mul_neg, mul_add, add_mul, mul_assoc, hc, hst, mul_one]
  abel

/-- An actual weak orthogonal gauge action is reversed by its transpose,
whose first weak derivative is already constructed by linear transport. -/
theorem gauged_inverse (hr : 0 < r)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) R D) :
    SobolevConnectionGauge.gauged (SobolevConnectionGauge.gauged A R D hR)
      (WeakOrthogonalTangent.transposeValue R) (WeakOrthogonalTangent.transposeGradient D)
      (inverse_orthogonal R hR) = A := by
  apply Lp.ext
  filter_upwards [SobolevConnectionGauge.gauged_ae A R D hR,
    SobolevConnectionGauge.gauged_ae (SobolevConnectionGauge.gauged A R D hR)
      (WeakOrthogonalTangent.transposeValue R) (WeakOrthogonalTangent.transposeGradient D)
      (inverse_orthogonal R hR),
    WeakOrthogonalTangent.transposeValue_ae R, WeakOrthogonalTangent.transposeGradient_ae D,
    WeakOrthogonalTangent.logarithmicDerivative_skew hr R D hw hR, hR] with x hi ho hv hd hs hRx
  ext i
  rw [ho i, hv, hd i, MatrixFiber.transpose_transpose, hi i,
    WeakMaurerCartan.transpose_direction_eq (R x) (D x i) hRx (hs i)]
  exact inverse_algebra (R x) (MatrixFiber.transpose (R x)) (D x i) (A x i) hRx

end
end YangMillsUniqueness.Gauge.WeakGaugeComposition
