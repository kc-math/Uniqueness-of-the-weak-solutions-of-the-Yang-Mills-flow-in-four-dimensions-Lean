import YangMillsUniqueness.Spatial.ThirdSobolevExponentialPointwise
import YangMillsUniqueness.Geometry.ClosedMatrixLie
import YangMillsUniqueness.Spatial.WeakClosedGroupTangent

/-!
# Actual W2,3 exponentials in a compact matrix group

The analytic W2,3 exponential is the literal pointwise matrix
exponential almost everywhere. Actual Lie membership of the original
potential therefore gives actual group membership of the resulting
field. Its exponential at the negative potential is a two-sided inverse
in the genuine W2,3 product and is its matrix transpose for Lie-valued
potentials. No Neumann inverse or gauge-openness assertion is included.
-/

namespace YangMillsUniqueness.Spatial.ThirdSobolevLieExponential
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph ThirdSobolevAlgebra
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball_lie_exp (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

theorem exponential_mem (G : ClosedMatrixGroup rank) (u : ThirdSobolevAlgebra.Space rank c r)
    (hu : ∀ᵐ x ∂domainMeasure (ball c r), value (ball c r) u x ∈ G.lie) :
    ∀ᵐ x ∂domainMeasure (ball c r), value (ball c r) (exponential c hr u) x ∈ G.carrier := by
  filter_upwards [ThirdSobolevExponentialPointwise.exponential_ae c hr u,hu] with x he hx
  rw [he]
  have hg : G.Generates (value (ball c r) u x) := hx
  simpa only [one_smul] using hg 1

theorem exponential_neg_mem (G : ClosedMatrixGroup rank) (u : ThirdSobolevAlgebra.Space rank c r)
    (hu : ∀ᵐ x ∂domainMeasure (ball c r), value (ball c r) u x ∈ G.lie) :
    ∀ᵐ x ∂domainMeasure (ball c r), value (ball c r) (exponential c hr (-u)) x ∈ G.carrier := by
  apply exponential_mem c hr G (-u)
  filter_upwards [hu,Lp.coeFn_neg (value (ball c r) u)] with x hx hneg
  rw [map_neg,hneg]
  exact G.lie.neg_mem hx

theorem exponential_orthogonal (G : ClosedMatrixGroup rank) (u : ThirdSobolevAlgebra.Space rank c r)
    (hu : ∀ᵐ x ∂domainMeasure (ball c r), value (ball c r) u x ∈ G.lie) :
    ∀ᵐ x ∂domainMeasure (ball c r),
      value (ball c r) (exponential c hr u) x *
          MatrixFiber.transpose (value (ball c r) (exponential c hr u) x) = 1 ∧
      MatrixFiber.transpose (value (ball c r) (exponential c hr u) x) *
          value (ball c r) (exponential c hr u) x = 1 := by
  filter_upwards [exponential_mem c hr G u hu] with x hx
  exact ⟨G.orthogonal _ hx,G.left_inverse hx⟩

theorem exponential_product_neg (u : ThirdSobolevAlgebra.Space rank c r) :
    ThirdSobolevProductWeak.product c hr (exponential c hr u) (exponential c hr (-u)) = unit c := by
  apply ThirdSobolevExt.value_injective _ isOpen_ball
  apply Lp.ext
  filter_upwards [ThirdSobolevProductWeak.product_value_ae c hr (exponential c hr u) (exponential c hr (-u)),
    ThirdSobolevExponentialPointwise.exponential_ae c hr u,
    ThirdSobolevExponentialPointwise.exponential_ae c hr (-u),
    Lp.coeFn_neg (value (ball c r) u),unit_ae (rank := rank) c (r := r)]
      with x hp he hne hneg hunit
  have hnu : value (ball c r) (-u) x = -value (ball c r) u x := by
    rw [map_neg]
    exact hneg
  letI : NormedAlgebra ℚ (MatrixFiber rank) :=
    NormedAlgebra.restrictScalars ℚ ℝ (MatrixFiber rank)
  rw [hp,he,hne,hnu,hunit,← NormedSpace.exp_add_of_commute (Commute.refl (value (ball c r) u x)).neg_right,
    add_neg_cancel,NormedSpace.exp_zero]

theorem exponential_neg_product (u : ThirdSobolevAlgebra.Space rank c r) :
    ThirdSobolevProductWeak.product c hr (exponential c hr (-u)) (exponential c hr u) = unit c := by
  simpa only [neg_neg] using exponential_product_neg c hr (-u)

theorem exponential_neg_transpose (G : ClosedMatrixGroup rank) (u : ThirdSobolevAlgebra.Space rank c r)
    (hu : ∀ᵐ x ∂domainMeasure (ball c r), value (ball c r) u x ∈ G.lie) :
    ∀ᵐ x ∂domainMeasure (ball c r),
      value (ball c r) (exponential c hr (-u)) x =
        MatrixFiber.transpose (value (ball c r) (exponential c hr u) x) := by
  filter_upwards [ThirdSobolevExponentialPointwise.exponential_ae c hr u,
    ThirdSobolevExponentialPointwise.exponential_ae c hr (-u),
    Lp.coeFn_neg (value (ball c r) u),hu] with x he hne hneg hx
  have hnu : value (ball c r) (-u) x = -value (ball c r) u x := by
    rw [map_neg]
    exact hneg
  rw [hne,hnu,he,OrthogonalTarget.transpose_exp,G.lie_skew hx]

/-- The same actual spatial gradient has the genuine group logarithmic
derivative, with no separate tangency assumption on the exponential. -/
theorem logarithmicDerivative_mem_lie (G : ClosedMatrixGroup rank) (u : ThirdSobolevAlgebra.Space rank c r)
    (hu : ∀ᵐ x ∂domainMeasure (ball c r), value (ball c r) u x ∈ G.lie) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i : Fin 4,
      MatrixFiber.transpose (value (ball c r) (exponential c hr u) x) *
          gradient (ball c r) (exponential c hr u) x i ∈ G.lie := by
  let S := exponential c hr u
  let S₂ := FiniteMeasureThree.lower (domainMeasure (ball c r)) (value (ball c r) S)
  let D₂ := FiniteMeasureThree.lower (domainMeasure (ball c r)) (gradient (ball c r) S)
  have hw : WeakGradient (ball c r) S₂ D₂ :=
    ThirdSobolevExt.lower_weak (ball c r) _ _ (weak_gradient (ball c r) S)
  have hg : ∀ᵐ x ∂domainMeasure (ball c r), S₂ x ∈ G.carrier := by
    filter_upwards [exponential_mem c hr G u hu,FiniteMeasureThree.lower_ae (domainMeasure (ball c r))
      (value (ball c r) S)] with x hx hS
    exact hS.symm ▸ hx
  have ht := WeakClosedGroupTangent.logarithmicDerivative_mem_lie G hr S₂ D₂ hw hg
  filter_upwards [ht,FiniteMeasureThree.lower_ae (domainMeasure (ball c r)) (value (ball c r) S),
    FiniteMeasureThree.lower_ae (domainMeasure (ball c r)) (gradient (ball c r) S)] with x hx hS hD
  intro i
  have hi := hx i
  simpa only [S₂,D₂,hS,hD] using hi

end
end YangMillsUniqueness.Spatial.ThirdSobolevLieExponential
