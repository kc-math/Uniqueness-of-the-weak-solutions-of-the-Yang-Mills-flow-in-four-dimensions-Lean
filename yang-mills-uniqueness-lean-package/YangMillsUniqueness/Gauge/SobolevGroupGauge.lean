import YangMillsUniqueness.Gauge.WeakGaugeComposition
import YangMillsUniqueness.Analysis.ClosedGroupLogarithmLp

/-!
# Actual weak gauges in a proper compact matrix group

The value, weak derivative and literal weak equation are retained together.
Products are the constructed Sobolev products, and their actual connection
actions compose without an assumed regularity or curvature law.
-/

namespace YangMillsUniqueness.Gauge.SobolevGroupGauge
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ} (G : ClosedMatrixGroup rank)

structure Data (c : Domain) (r : ℝ) where
  value : ClosedGroupLogarithmLp.Value (μ := domainMeasure (ball c r)) G
  derivative : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))
  weak_gradient : WeakGradient (ball c r) value.val derivative

namespace Data
variable {G}

theorem orthogonal (W : Data G c r) : ∀ᵐ x ∂domainMeasure (ball c r),
    W.value.val x*MatrixFiber.transpose (W.value.val x)=1 :=
  W.value.property.mono fun _ hx => G.orthogonal _ hx

def compose (hr : 0 < r) (R S : Data G c r) : Data G c r where
  value := ⟨WeakOrthogonalProduct.value R.value.val S.value.val S.orthogonal,by
    filter_upwards [WeakOrthogonalProduct.value_ae R.value.val S.value.val S.orthogonal,
      R.value.property,S.value.property] with x he hR hS
    rw [he]
    exact G.mul_mem hR hS⟩
  derivative := WeakOrthogonalProduct.gradient R.value.val S.value.val R.orthogonal S.orthogonal R.derivative S.derivative
  weak_gradient := WeakOrthogonalProduct.weakGradient R.value.val S.value.val R.orthogonal S.orthogonal
    hr R.derivative S.derivative R.weak_gradient S.weak_gradient

theorem compose_value_ae (hr : 0 < r) (R S : Data G c r) :
    (compose hr R S).value.val =ᵐ[domainMeasure (ball c r)] fun x => R.value.val x*S.value.val x :=
  WeakOrthogonalProduct.value_ae R.value.val S.value.val S.orthogonal

theorem compose_derivative_ae (hr : 0 < r) (R S : Data G c r) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
      (compose hr R S).derivative x i=R.derivative x i*S.value.val x+R.value.val x*S.derivative x i :=
  WeakOrthogonalProduct.gradient_ae R.value.val S.value.val R.orthogonal S.orthogonal R.derivative S.derivative

def gauged (W : Data G c r) (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :=
  SobolevConnectionGauge.gauged A W.value.val W.derivative W.orthogonal

theorem gauged_ae (W : Data G c r) (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
      W.gauged A x i=MatrixFiber.transpose (W.value.val x)*W.derivative x i+
        MatrixFiber.transpose (W.value.val x)*A x i*W.value.val x :=
  SobolevConnectionGauge.gauged_ae _ _ _ _

theorem gauged_compose (hr : 0 < r) (R S : Data G c r)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    (compose hr R S).gauged A=S.gauged (R.gauged A) :=
  (WeakGaugeComposition.gauged_compose R.value.val S.value.val R.orthogonal S.orthogonal A R.derivative S.derivative).symm

theorem gauged_add (W : Data G c r) (A B : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    W.gauged (A+B)=W.gauged A+FixedOrthogonalConjugation.coefficient W.value.val W.orthogonal B := by
  change _+FixedOrthogonalConjugation.coefficient W.value.val W.orthogonal (A+B)=_
  change _+(FixedOrthogonalConjugation.coefficientL W.value.val W.orthogonal) (A+B)=_
  rw [map_add]
  exact (add_assoc _ _ _).symm

end Data
end
end YangMillsUniqueness.Gauge.SobolevGroupGauge
