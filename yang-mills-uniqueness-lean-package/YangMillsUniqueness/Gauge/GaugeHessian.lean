import YangMillsUniqueness.Spatial.OrthogonalLpAction
import YangMillsUniqueness.Spatial.CriticalMatrixProducts
import YangMillsUniqueness.Spatial.WeakConnectionSobolev
import YangMillsUniqueness.Spatial.WeakCoulombSubtraction

/-!
# Actual L2 Hessians from the first-order weak gauge equation

For an orthogonal W1,2 gauge between actual H1 connection forms,
the first-order equation gives an L4 gauge derivative. The L1 weak
product rule then identifies its second derivatives with constructed
L2 products. H2 regularity of the gauge is a conclusion; H1 regularity
of both connection forms remains an explicit hypothesis.
-/

namespace YangMillsUniqueness.Gauge.GaugeHessian

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}

def componentFour (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))) (i : Fin 4) :
    Lp (MatrixFiber rank) 4 (domainMeasure (ball c r)) :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).compLpL 4 (domainMeasure (ball c r)) a

theorem componentFour_ae (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))) (i : Fin 4) :
    componentFour a i =ᵐ[domainMeasure (ball c r)] fun x => a x i :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).coeFn_compLpL a

theorem norm_componentFour_le (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))) (i : Fin 4) :
    ‖componentFour a i‖ ≤ ‖a‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [componentFour_ae a i] with x hx
  rw [hx]
  exact PiLp.norm_apply_le (a x) i

variable (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (hS : ∀ᵐ x ∂domainMeasure (ball c r), S x*MatrixFiber.transpose (S x) = 1)

def gradientFour (A a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))) :
    Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)) :=
  OrthogonalLpAction.firstOrder (Lp.aestronglyMeasurable S) hS A a

theorem norm_gradientFour_le (A a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))) :
    ‖gradientFour S hS A a‖ ≤ ‖a‖+‖A‖ := OrthogonalLpAction.norm_firstOrder_le _ _ _ _

theorem gradientFour_ae (q v : Values (rank := rank) c r)
    (A a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (hA : A =ᵐ[domainMeasure (ball c r)] coefficientField q)
    (ha : a =ᵐ[domainMeasure (ball c r)] coefficientField v)
    (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hg : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, E x i = S x*v i x-q i x*S x) :
    gradientFour S hS A a =ᵐ[domainMeasure (ball c r)] E := by
  filter_upwards [OrthogonalLpAction.firstOrder_ae (Lp.aestronglyMeasurable S) hS A a,
    hA, ha, hg] with x hx hAx hax hge
  ext i
  change ∀ i, gradientFour S hS A a x i = _ at hx
  rw [hx i, hAx, hax]
  exact (hge i).symm

def hessian (E : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (A a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (D B : Gradients (rank := rank) c r) (i : Fin 4) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  (CriticalMatrixProducts.right _ (componentFour a i) E +
      OrthogonalLpAction.left (Lp.aestronglyMeasurable S) hS (B i)) -
    (OrthogonalLpAction.right (Lp.aestronglyMeasurable S) hS (D i) +
      CriticalMatrixProducts.left _ (componentFour A i) E)

theorem hessian_ae (E : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (A a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (D B : Gradients (rank := rank) c r) (i : Fin 4) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ j,
      hessian S hS E A a D B i x j =
        (E x j*a x i+S x*B i x j)-(D i x j*S x+A x i*E x j) := by
  let P := CriticalMatrixProducts.right _ (componentFour a i) E
  let L := OrthogonalLpAction.left (Lp.aestronglyMeasurable S) hS (B i)
  let R := OrthogonalLpAction.right (Lp.aestronglyMeasurable S) hS (D i)
  let Q := CriticalMatrixProducts.left _ (componentFour A i) E
  filter_upwards [Lp.coeFn_sub (P+L) (R+Q), Lp.coeFn_add P L, Lp.coeFn_add R Q,
    CriticalMatrixProducts.right_ae _ (componentFour a i) E,
    OrthogonalLpAction.left_ae (Lp.aestronglyMeasurable S) hS (B i),
    OrthogonalLpAction.right_ae (Lp.aestronglyMeasurable S) hS (D i),
    CriticalMatrixProducts.left_ae _ (componentFour A i) E,
    componentFour_ae a i, componentFour_ae A i] with x hx hl hr hp hL hR hq ha hA
  intro j
  change hessian S hS E A a D B i x = _ at hx
  rw [hx]
  change (P+L : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) x j -
    (R+Q : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) x j = _
  rw [hl, hr]
  change (P x j+L x j)-(R x j+Q x j) = _
  rw [hp j, hL j, hR j, hq j, ha, hA]

theorem norm_hessian_le (E : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (A a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (D B : Gradients (rank := rank) c r) (i : Fin 4) :
    ‖hessian S hS E A a D B i‖ ≤ ‖B i‖+‖D i‖+‖E‖*(‖a‖+‖A‖) := by
  calc
    _ ≤ (‖CriticalMatrixProducts.right _ (componentFour a i) E‖+
        ‖OrthogonalLpAction.left (Lp.aestronglyMeasurable S) hS (B i)‖) +
        (‖OrthogonalLpAction.right (Lp.aestronglyMeasurable S) hS (D i)‖+
        ‖CriticalMatrixProducts.left _ (componentFour A i) E‖) :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ (‖componentFour a i‖*‖E‖+‖B i‖)+(‖D i‖+‖componentFour A i‖*‖E‖) :=
      add_le_add (add_le_add (CriticalMatrixProducts.norm_right_le _ _ _) (OrthogonalLpAction.norm_left _ _ _).le)
        (add_le_add (OrthogonalLpAction.norm_right _ _ _).le (CriticalMatrixProducts.norm_left_le _ _ _))
    _ ≤ (‖a‖*‖E‖+‖B i‖)+(‖D i‖+‖A‖*‖E‖) := by
      gcongr
      · exact norm_componentFour_le a i
      · exact norm_componentFour_le A i
    _ = _ := by ring


/-- The literal second weak derivative is obtained from the first-order
relation by the proved L1 product rule, with every product upgraded to L2
only after constructing the L4 first derivative. -/
theorem weakGradient_hessian (hr : 0 < r)
    (q v : Values (rank := rank) c r) (D B : Gradients (rank := rank) c r)
    (hq : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hv : ∀ i, WeakGradient (ball c r) (v i) (B i))
    (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hwS : WeakGradient (ball c r) S E)
    (A a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)))
    (hA : A =ᵐ[domainMeasure (ball c r)] coefficientField q)
    (ha : a =ᵐ[domainMeasure (ball c r)] coefficientField v)
    (hg : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, E x i = S x*v i x-q i x*S x)
    (i : Fin 4) :
    WeakGradient (ball c r) (fun x => E x i)
      (hessian S hS (gradientFour S hS A a) A a D B i) := by
  have hl := WeakMatrixProduct.weakGradient_product hr S E hwS (v i) (B i) (hv i)
  have hr := WeakMatrixProduct.weakGradient_product hr (q i) (D i) (hq i) S E hwS
  apply SmoothWeakGradient.weakGradient_congr (WeakCoulombSubtraction.weakGradient_sub hl hr)
  · filter_upwards [WeakMatrixProduct.valueProduct_ae S (v i),
      WeakMatrixProduct.valueProduct_ae (q i) S, hg] with x hx hy hge
    change WeakMatrixProduct.valueProduct S (v i) x-WeakMatrixProduct.valueProduct (q i) S x = E x i
    rw [hx, hy, hge i]
  · filter_upwards [WeakMatrixProduct.gradientProduct_ae S E (v i) (B i),
      WeakMatrixProduct.gradientProduct_ae (q i) (D i) S E,
      hessian_ae S hS (gradientFour S hS A a) A a D B i,
      gradientFour_ae S hS q v A a hA ha E hg, hA, ha] with x hl hr hH hE hAx hax
    ext j
    change WeakMatrixProduct.gradientProduct S E (v i) (B i) x j-
      WeakMatrixProduct.gradientProduct (q i) (D i) S E x j = _
    rw [hl j, hr j, hH j, hE, hAx, hax]
    rfl

end
end YangMillsUniqueness.Gauge.GaugeHessian
