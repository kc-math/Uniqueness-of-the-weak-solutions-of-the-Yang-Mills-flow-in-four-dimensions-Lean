import YangMillsUniqueness.Analysis.ClosedGroupLogarithmLp
import YangMillsUniqueness.Spatial.WeakOrthogonalProduct
import YangMillsUniqueness.Gauge.WeakMaurerCartan
import YangMillsUniqueness.Spatial.CriticalPoincareBridge

/-!
# Actual relative weak gauges and their normalized increments

The W1,2 product and inverse rules construct the spatial derivative of
R-transpose S. Orthogonal weak tangency and the two original spatial
gauge equations derive its forced relative equation. No spatial L4
regularity of the physical connection fields is needed.
-/

namespace YangMillsUniqueness.Spatial.RelativeGaugeSobolev

noncomputable section
open MeasureTheory Geometry Filter Set Metric
open WeakCoulombAlignment ClosedGroupLogarithmLp
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ} (G : ClosedMatrixGroup rank)
    (R S : Value (μ := domainMeasure (ball c r)) G)

def relative : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) := logarithm G R S.val

theorem relative_ae : relative G R S =ᵐ[domainMeasure (ball c r)]
    fun x => MatrixFiber.transpose (R.val x)*S.val x := logarithm_ae G R S.val

theorem relative_mem : ∀ᵐ x ∂domainMeasure (ball c r), relative G R S x ∈ G.carrier := by
  filter_upwards [relative_ae G R S, R.property, S.property] with x hx hR hS
  rw [hx]
  exact G.mul_mem (G.transpose_mem hR) hS

theorem transpose_orthogonal : ∀ᵐ x ∂domainMeasure (ball c r),
    WeakOrthogonalTangent.transposeValue R.val x*
      MatrixFiber.transpose (WeakOrthogonalTangent.transposeValue R.val x) = 1 := by
  filter_upwards [WeakOrthogonalTangent.transposeValue_ae R.val, R.property] with x hx hR
  rw [hx, MatrixFiber.transpose_transpose]
  exact G.left_inverse hR

def gradient (D E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  WeakOrthogonalProduct.gradient (WeakOrthogonalTangent.transposeValue R.val) S.val
    (transpose_orthogonal G R) (S.property.mono fun _ hx => G.orthogonal _ hx)
    (WeakOrthogonalTangent.transposeGradient D) E

theorem gradient_ae (D E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
      gradient G R S D E x i = MatrixFiber.transpose (D x i)*S.val x+MatrixFiber.transpose (R.val x)*E x i := by
  filter_upwards [WeakOrthogonalProduct.gradient_ae (WeakOrthogonalTangent.transposeValue R.val) S.val
    (transpose_orthogonal G R) (S.property.mono fun _ hx => G.orthogonal _ hx)
    (WeakOrthogonalTangent.transposeGradient D) E,
    WeakOrthogonalTangent.transposeValue_ae R.val, WeakOrthogonalTangent.transposeGradient_ae D] with x hx ht hd
  intro i
  exact (hx i).trans (by rw [ht, hd i])

theorem weakGradient (hr : 0 < r)
    (D E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hD : WeakGradient (ball c r) R.val D) (hE : WeakGradient (ball c r) S.val E) :
    WeakGradient (ball c r) (relative G R S) (gradient G R S D E) := by
  apply SmoothWeakGradient.weakGradient_congr
    (WeakOrthogonalProduct.weakGradient (WeakOrthogonalTangent.transposeValue R.val) S.val
      (transpose_orthogonal G R) (S.property.mono fun _ hx => G.orthogonal _ hx) hr
      (WeakOrthogonalTangent.transposeGradient D) E
      (WeakOrthogonalTangent.weakGradient_transpose R.val D hD) hE) _ (EventuallyEq.refl _ _)
  filter_upwards [WeakOrthogonalProduct.value_ae (WeakOrthogonalTangent.transposeValue R.val) S.val
    (S.property.mono fun _ hx => G.orthogonal _ hx),
    WeakOrthogonalTangent.transposeValue_ae R.val, relative_ae G R S] with x hx ht hq
  rw [hx, ht, hq]

private theorem forced_algebra {K : Type*} [Ring K] (R R' S D E A B a b : K)
    (hleft : R'*R = 1) (hright : R*R' = 1)
    (hD : D = R*a-A*R) (hE : E = S*b-B*S) :
    (-(R'*D*R'))*S+R'*E = (R'*S)*b-a*(R'*S)+R'*(A-B)*S := by
  rw [hD, hE]
  calc
    _ = -((R'*R)*a*(R'*S))+R'*A*(R*R')*S+(R'*S)*b-R'*B*S := by noncomm_ring
    _ = _ := by rw [hleft, hright]; noncomm_ring

/-- The forcing is the actual physical connection difference, without
a critical-norm assumption on either physical field. -/
theorem forced_equation (hr : 0 < r)
    (D E A B a b : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hD : WeakGradient (ball c r) R.val D)
    (hDR : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, D x i = R.val x*a x i-A x i*R.val x)
    (hES : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, E x i = S.val x*b x i-B x i*S.val x) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
      gradient G R S D E x i = relative G R S x*b x i-a x i*relative G R S x+
        MatrixFiber.transpose (R.val x)*(A x i-B x i)*S.val x := by
  filter_upwards [gradient_ae G R S D E, relative_ae G R S, R.property, hDR, hES,
    WeakOrthogonalTangent.logarithmicDerivative_skew hr R.val D hD
      (R.property.mono fun _ hx => G.orthogonal _ hx)] with x hd hq hR hr hs ht
  intro i
  rw [hd i, hq, Gauge.WeakMaurerCartan.transpose_direction_eq (R.val x) (D x i)
    (G.orthogonal _ hR) (ht i)]
  exact forced_algebra (R.val x) (MatrixFiber.transpose (R.val x)) (S.val x)
    (D x i) (E x i) (A x i) (B x i) (a x i) (b x i) (G.left_inverse hR) (G.orthogonal _ hR) (hr i) (hs i)

def increment : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) := logarithm G R (S.val-R.val)

theorem increment_ae : increment G R S =ᵐ[domainMeasure (ball c r)] fun x => relative G R S x-1 := by
  filter_upwards [logarithm_ae G R (S.val-R.val), Lp.coeFn_sub S.val R.val,
    relative_ae G R S, R.property] with x hx hs hq hR
  change increment G R S x = _ at hx
  rw [hx, hs, hq]
  change MatrixFiber.transpose (R.val x)*(S.val x-R.val x) = _
  rw [mul_sub, G.left_inverse hR]

theorem norm_increment : ‖increment G R S‖ = ‖S.val-R.val‖ := norm_logarithm G R (S.val-R.val)

theorem weakGradient_increment (hr : 0 < r)
    (D E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hD : WeakGradient (ball c r) R.val D) (hE : WeakGradient (ball c r) S.val E) :
    WeakGradient (ball c r) (increment G R S) (gradient G R S D E) :=
  SmoothWeakGradient.weakGradient_congr
    (CriticalPoincareBridge.weakGradient_sub_const (weakGradient G R S hr D E hD hE) 1)
    (increment_ae G R S).symm (EventuallyEq.refl _ _)

end
end YangMillsUniqueness.Spatial.RelativeGaugeSobolev
