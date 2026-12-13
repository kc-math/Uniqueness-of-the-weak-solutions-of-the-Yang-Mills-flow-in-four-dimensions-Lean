import YangMillsUniqueness.Spatial.WeakMatrixProduct
import YangMillsUniqueness.Spatial.GaugeGradientBound

/-!
# Weak derivatives of actual orthogonal gauge maps are tangent

The proved L1 product rule differentiates S-transpose S = I using actual
weak gradients. L1 uniqueness makes the symmetric derivative vanish.
Thus S-transpose dS is skew almost everywhere, without an assumed weak
chain rule or tangent-space condition.
-/

namespace YangMillsUniqueness.Spatial.WeakOrthogonalTangent

noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}

def transposeValue (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) :
    Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  MatrixFiber.transposeL.compLpL 2 (domainMeasure (ball c r)) q

theorem transposeValue_ae (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) :
    transposeValue q =ᵐ[domainMeasure (ball c r)] fun x => MatrixFiber.transpose (q x) :=
  MatrixFiber.transposeL.coeFn_compLpL q

def transposeGradient (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  (mapCoefficientsCLM MatrixFiber.transposeL).compLpL 2 (domainMeasure (ball c r)) D

theorem transposeGradient_ae (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, transposeGradient D x i = MatrixFiber.transpose (D x i) := by
  filter_upwards [(mapCoefficientsCLM MatrixFiber.transposeL).coeFn_compLpL D] with x hx
  intro i
  change transposeGradient D x = _ at hx
  rw [hx]
  rfl

theorem weakGradient_transpose
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) :
    WeakGradient (ball c r) (transposeValue q) (transposeGradient D) :=
  SmoothWeakGradient.weakGradient_congr (hw.map (ball c r) MatrixFiber.transposeL)
    (transposeValue_ae q).symm
    ((mapCoefficientsCLM MatrixFiber.transposeL).coeFn_compLpL D).symm

/-- The logarithmic derivative is actually skew for every W1,2
orthogonal map, with no independent tangent-space premise. -/
theorem logarithmicDerivative_skew (hr : 0 < r)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) S D)
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x * MatrixFiber.transpose (S x) = 1) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
      MatrixFiber.transpose (MatrixFiber.transpose (S x) * D x i) =
        -(MatrixFiber.transpose (S x) * D x i) := by
  let q := WeakMatrixProduct.valueProduct (transposeValue S) S
  let E := WeakMatrixProduct.gradientProduct (transposeValue S) (transposeGradient D) S D
  have hwq : WeakGradient (ball c r) q E := WeakMatrixProduct.weakGradient_product hr
    _ _ (weakGradient_transpose S D hw) _ _ hw
  have hq : q =ᵐ[domainMeasure (ball c r)] fun _ => 1 := by
    filter_upwards [WeakMatrixProduct.valueProduct_ae (transposeValue S) S,
      transposeValue_ae S, hS] with x hx hy ho
    change q x = _ at hx
    rw [hx, hy]
    simpa only [MatrixFiber.transpose_transpose] using GaugeGradientBound.transpose_orthogonal (S x) ho
  have hwconst : WeakGradient (ball c r) q
      (0 : Lp (CoefficientFiber rank) 1 (domainMeasure (ball c r))) := by
    apply SmoothWeakGradient.weakGradient_congr
      (SmoothWeakGradient.weakGradient_coordinateGradient
        (f := fun _ : Domain => (1 : MatrixFiber rank)) contDiff_const (ball c r)) hq.symm
    filter_upwards [Lp.coeFn_zero (CoefficientFiber rank) 1 (domainMeasure (ball c r))] with x hx
    rw [hx]
    ext i
    simp only [SmoothWeakGradient.coordinateGradient_apply, fderiv_const_apply,
      zero_apply, PiLp.zero_apply, Pi.zero_apply]
  have hE : E = 0 := WeakGradientL1.weakGradient_unique q E 0 hwq hwconst
  filter_upwards [WeakMatrixProduct.gradientProduct_ae (transposeValue S) (transposeGradient D) S D,
    transposeValue_ae S, transposeGradient_ae D,
    Lp.coeFn_zero (CoefficientFiber rank) 1 (domainMeasure (ball c r))] with x hx hv hD hz
  intro i
  change ∀ i, E x i = _ at hx
  have he := hx i
  rw [hE, hz] at he
  rw [hD i, hv] at he
  change 0 = MatrixFiber.transpose (D x i) * S x + MatrixFiber.transpose (S x) * D x i at he
  rw [MatrixFiber.transpose_mul, MatrixFiber.transpose_transpose]
  exact eq_neg_of_add_eq_zero_left he.symm

end
end YangMillsUniqueness.Spatial.WeakOrthogonalTangent
