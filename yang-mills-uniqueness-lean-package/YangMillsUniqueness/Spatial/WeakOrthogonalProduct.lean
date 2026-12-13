import YangMillsUniqueness.Spatial.WeakMatrixProduct
import YangMillsUniqueness.Spatial.OrthogonalLpAction

/-!
# Composition of actual W1,2 orthogonal gauges

The product is constructed in L2, its weak derivative is constructed
in L2, and orthogonality is preserved. The weak product identity is
first proved at L1 and transferred to these actual L2 representatives.
No smooth target-valued approximation or second derivative is assumed.
-/

namespace YangMillsUniqueness.Spatial.WeakOrthogonalProduct

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}

variable (R S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (hR : ∀ᵐ x ∂domainMeasure (ball c r), R x*MatrixFiber.transpose (R x) = 1)
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x*MatrixFiber.transpose (S x) = 1)

include hS in
theorem memLp_product : MemLp (fun x => R x*S x) 2 (domainMeasure (ball c r)) := by
  refine (Lp.memLp R).congr_norm ((Lp.aestronglyMeasurable R).mul (Lp.aestronglyMeasurable S)) ?_
  filter_upwards [hS] with x hx
  exact (Gauge.norm_right_mul_orthogonal (R x) (S x) hx).symm

def value : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  (memLp_product R S hS).toLp (fun x => R x*S x)

theorem value_ae : value R S hS =ᵐ[domainMeasure (ball c r)] fun x => R x*S x := MemLp.coeFn_toLp _

include hR in
theorem orthogonal : ∀ᵐ x ∂domainMeasure (ball c r),
    value R S hS x*MatrixFiber.transpose (value R S hS x) = 1 := by
  filter_upwards [value_ae R S hS, hR, hS] with x hx hr hs
  rw [hx, MatrixFiber.transpose_mul]
  calc
    (R x*S x)*(MatrixFiber.transpose (S x)*MatrixFiber.transpose (R x)) =
        R x*(S x*MatrixFiber.transpose (S x))*MatrixFiber.transpose (R x) := by noncomm_ring
    _ = 1 := by rw [hs, mul_one, hr]

def gradient (D E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  OrthogonalLpAction.right (Lp.aestronglyMeasurable S) hS D +
    OrthogonalLpAction.left (Lp.aestronglyMeasurable R) hR E

theorem gradient_ae (D E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, gradient R S hR hS D E x i = D x i*S x+R x*E x i := by
  filter_upwards [Lp.coeFn_add (OrthogonalLpAction.right (Lp.aestronglyMeasurable S) hS D)
      (OrthogonalLpAction.left (Lp.aestronglyMeasurable R) hR E),
    OrthogonalLpAction.right_ae (Lp.aestronglyMeasurable S) hS D,
    OrthogonalLpAction.left_ae (Lp.aestronglyMeasurable R) hR E] with x hx hd he
  intro i
  change gradient R S hR hS D E x = _ at hx
  rw [hx]
  exact congrArg₂ (· + ·) (hd i) (he i)

theorem norm_gradient_le (D E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    ‖gradient R S hR hS D E‖ ≤ ‖D‖+‖E‖ :=
  (norm_add_le _ _).trans_eq (by rw [OrthogonalLpAction.norm_right, OrthogonalLpAction.norm_left])

theorem weakGradient (hr : 0 < r)
    (D E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hD : WeakGradient (ball c r) R D) (hE : WeakGradient (ball c r) S E) :
    WeakGradient (ball c r) (value R S hS) (gradient R S hR hS D E) := by
  apply SmoothWeakGradient.weakGradient_congr (WeakMatrixProduct.weakGradient_product hr R D hD S E hE)
  · exact (WeakMatrixProduct.valueProduct_ae R S).trans (value_ae R S hS).symm
  · filter_upwards [WeakMatrixProduct.gradientProduct_ae R D S E, gradient_ae R S hR hS D E] with x hx hy
    exact PiLp.ext (fun i => (hx i).trans (hy i).symm)

end
end YangMillsUniqueness.Spatial.WeakOrthogonalProduct
