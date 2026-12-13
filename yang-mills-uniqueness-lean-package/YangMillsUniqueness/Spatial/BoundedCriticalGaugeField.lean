import YangMillsUniqueness.Spatial.BoundedCriticalH1Multiplier
import YangMillsUniqueness.Gauge.GaugeHessian
import YangMillsUniqueness.Analysis.DiscreteRelativeGenerator

/-!
# The existing weak gauge has a genuine bounded critical first derivative

Orthogonality supplies an actual bounded value. The literal first-order
gauge equation with L4 physical and transformed coefficients supplies an
actual L4 derivative, identified with the original weak derivative.
Consequently the bounded W1,4 multiplier is constructed for each existing
node, without assuming W2,3 or a stronger derivative of that gauge.
-/

namespace YangMillsUniqueness.Spatial.BoundedCriticalGaugeField
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BoundedCriticalH1Multiplier
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {c : Domain} {r : ℝ}

theorem bounded_memLp (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x*MatrixFiber.transpose (S x)=1) :
    MemLp S ∞ (domainMeasure (ball c r)) := by
  apply memLp_top_of_bound (Lp.aestronglyMeasurable S) ‖(1 : MatrixFiber rank)‖
  exact hS.mono fun x hx => (OrthogonalTarget.norm_eq_norm_one hx).le

def boundedValue (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x*MatrixFiber.transpose (S x)=1) :
    Lp (MatrixFiber rank) ∞ (domainMeasure (ball c r)) := (bounded_memLp S hS).toLp S

theorem boundedValue_ae (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x*MatrixFiber.transpose (S x)=1) :
    boundedValue S hS =ᵐ[domainMeasure (ball c r)] S := MemLp.coeFn_toLp _

theorem derivative_four_ae (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x*MatrixFiber.transpose (S x)=1)
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (A a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (he : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i : Fin 4, D x i=S x*a x i-A x i*S x) :
    Gauge.GaugeHessian.gradientFour S hS A a =ᵐ[domainMeasure (ball c r)] D := by
  filter_upwards [OrthogonalLpAction.firstOrder_ae (Lp.aestronglyMeasurable S) hS A a,he] with x hx hd
  exact PiLp.ext fun i => (hx i).trans (hd i).symm

def ofEquation (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x*MatrixFiber.transpose (S x)=1)
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) S D)
    (A a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (he : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i : Fin 4, D x i=S x*a x i-A x i*S x) :
    Field rank c r where
  value := boundedValue S hS
  gradient := Gauge.GaugeHessian.gradientFour S hS A a
  weak_gradient := SmoothWeakGradient.weakGradient_congr hw (boundedValue_ae S hS).symm
    (derivative_four_ae S hS D A a he).symm

theorem norm_derivative_le (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x*MatrixFiber.transpose (S x)=1)
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) S D)
    (A a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (he : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i : Fin 4, D x i=S x*a x i-A x i*S x) :
    ‖(ofEquation S hS D hw A a he).gradient‖≤‖a‖+‖A‖ :=
  Gauge.GaugeHessian.norm_gradientFour_le S hS A a

def transpose (S : Field rank c r) : Field rank c r where
  value := MatrixFiber.transposeL.compLpL ∞ (domainMeasure (ball c r)) S.value
  gradient := (mapCoefficientsCLM MatrixFiber.transposeL).compLpL 4 (domainMeasure (ball c r)) S.gradient
  weak_gradient := SmoothWeakGradient.weakGradient_congr
    (S.weak_gradient.map (ball c r) MatrixFiber.transposeL)
    (MatrixFiber.transposeL.coeFn_compLpL S.value).symm
    ((mapCoefficientsCLM MatrixFiber.transposeL).coeFn_compLpL S.gradient).symm

theorem transpose_value_ae (S : Field rank c r) :
    (transpose S).value =ᵐ[domainMeasure (ball c r)] fun x => MatrixFiber.transpose (S.value x) :=
  MatrixFiber.transposeL.coeFn_compLpL S.value
theorem transpose_gradient_ae (S : Field rank c r) :
    (transpose S).gradient =ᵐ[domainMeasure (ball c r)] fun x => mapCoefficients MatrixFiber.transposeL (S.gradient x) :=
  (mapCoefficientsCLM MatrixFiber.transposeL).coeFn_compLpL S.gradient

theorem node_equation_four {G : ClosedMatrixGroup rank} (P : DiscreteRelativeGenerator.Node G c r)
    (A : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (hA : A =ᵐ[domainMeasure (ball c r)] P.physical) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i : Fin 4,
      P.derivative x i=P.gauge.val x*P.connection.four x i-A x i*P.gauge.val x := by
  filter_upwards [P.derivative_ae,hA,P.connection.four_ae,P.connection.two_ae] with x hd hAx hf ht
  intro i
  have ha : P.connection.four x=P.connection.two x := hf.trans ht.symm
  rw [hd i,← hAx,← ha]

def ofNode {G : ClosedMatrixGroup rank} (P : DiscreteRelativeGenerator.Node G c r)
    (A : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (hA : A =ᵐ[domainMeasure (ball c r)] P.physical) : Field rank c r :=
  ofEquation P.gauge.val P.orthogonal.property P.derivative P.weak_gradient A P.connection.four
    (node_equation_four P A hA)

theorem ofNode_value_ae {G : ClosedMatrixGroup rank} (P : DiscreteRelativeGenerator.Node G c r)
    (A : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (hA : A =ᵐ[domainMeasure (ball c r)] P.physical) :
    (ofNode P A hA).value =ᵐ[domainMeasure (ball c r)] P.gauge.val :=
  boundedValue_ae P.gauge.val P.orthogonal.property

theorem ofNode_gradient_ae {G : ClosedMatrixGroup rank} (P : DiscreteRelativeGenerator.Node G c r)
    (A : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (hA : A =ᵐ[domainMeasure (ball c r)] P.physical) :
    (ofNode P A hA).gradient =ᵐ[domainMeasure (ball c r)] P.derivative :=
  derivative_four_ae P.gauge.val P.orthogonal.property P.derivative A P.connection.four
    (node_equation_four P A hA)

end
end YangMillsUniqueness.Spatial.BoundedCriticalGaugeField
