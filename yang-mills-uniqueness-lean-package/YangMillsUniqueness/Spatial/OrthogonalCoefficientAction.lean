import YangMillsUniqueness.Spatial.OrthogonalLpAction
import YangMillsUniqueness.Spatial.WeakGaugeLimit
import YangMillsUniqueness.Analysis.WeakStrongPairing

/-!
# Actual Hilbert adjoints for orthogonal coefficient multiplication

The two-sided action Q-transpose B R is a constructed linear isometry in
the actual coefficient L2 space. Its Hilbert adjoint is the action of the
two transposed gauges. These identities supply strong test vectors for
passing weak connection limits through varying orthogonal gauges.
-/

namespace YangMillsUniqueness.Spatial.OrthogonalCoefficientAction

noncomputable section
open MeasureTheory Geometry Filter
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {rank : ℕ}
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

abbrev Value := {Q : Lp (MatrixFiber rank) 2 μ //
  ∀ᵐ x ∂μ, Q x*MatrixFiber.transpose (Q x) = 1}

def transpose (Q : Value (rank := rank) (μ := μ)) : Value (rank := rank) (μ := μ) :=
  ⟨MatrixFiber.transposeL.compLpL 2 μ Q.val, by
    filter_upwards [MatrixFiber.transposeL.coeFn_compLpL Q.val, Q.property] with x hx hQ
    rw [hx]
    exact GaugeGradientBound.transpose_orthogonal _ hQ⟩

theorem transpose_ae (Q : Value (rank := rank) (μ := μ)) :
    (transpose Q).val =ᵐ[μ] fun x => MatrixFiber.transpose (Q.val x) :=
  MatrixFiber.transposeL.coeFn_compLpL Q.val

theorem continuous_transpose : Continuous (transpose (rank := rank) (μ := μ)) :=
  ((MatrixFiber.transposeL.compLpL 2 μ).continuous.comp continuous_subtype_val).subtype_mk _

def action (Q R : Value (rank := rank) (μ := μ)) (B : Lp (CoefficientFiber rank) 2 μ) :
    Lp (CoefficientFiber rank) 2 μ :=
  OrthogonalLpAction.action (Lp.aestronglyMeasurable Q.val) (Lp.aestronglyMeasurable R.val)
    Q.property R.property B

theorem action_ae_field (Q R : Value (rank := rank) (μ := μ)) (B : Lp (CoefficientFiber rank) 2 μ) :
    action Q R B =ᵐ[μ] fun x => GaugeForcing.action (Q.val x) (R.val x) (B x) :=
  OrthogonalLpAction.action_ae (Lp.aestronglyMeasurable Q.val) (Lp.aestronglyMeasurable R.val)
    Q.property R.property B

theorem action_ae (Q R : Value (rank := rank) (μ := μ)) (B : Lp (CoefficientFiber rank) 2 μ) :
    ∀ᵐ x ∂μ, ∀ i, action Q R B x i = MatrixFiber.transpose (Q.val x)*B x i*R.val x := by
  filter_upwards [OrthogonalLpAction.action_ae (Lp.aestronglyMeasurable Q.val)
    (Lp.aestronglyMeasurable R.val) Q.property R.property B] with x hx
  intro i
  exact congrArg (fun V : CoefficientFiber rank => V i) hx

theorem norm_action (Q R : Value (rank := rank) (μ := μ)) (B : Lp (CoefficientFiber rank) 2 μ) :
    ‖action Q R B‖ = ‖B‖ := OrthogonalLpAction.norm_action _ _ _ _ _

theorem action_sub (Q R : Value (rank := rank) (μ := μ)) (B C : Lp (CoefficientFiber rank) 2 μ) :
    action Q R (B-C) = action Q R B-action Q R C := by
  apply Lp.ext
  filter_upwards [action_ae Q R (B-C), action_ae Q R B, action_ae Q R C,
    Lp.coeFn_sub B C, Lp.coeFn_sub (action Q R B) (action Q R C)] with x hc hb hd hi ho
  rw [ho]
  ext i
  change action Q R (B-C) x i = action Q R B x i-action Q R C x i
  rw [hc i, hb i, hd i, hi]
  change MatrixFiber.transpose (Q.val x)*(B x i-C x i)*R.val x = _
  rw [mul_sub, sub_mul]

theorem inner_action (Q R : Value (rank := rank) (μ := μ))
    (B Z : Lp (CoefficientFiber rank) 2 μ) :
    inner ℝ (action Q R B) Z = inner ℝ B (action (transpose Q) (transpose R) Z) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [action_ae Q R B, action_ae (transpose Q) (transpose R) Z,
    transpose_ae Q, transpose_ae R] with x hb hz hq hr
  simp only [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [hb i, hz i, hq, hr, MatrixFiber.transpose_transpose,
    MatrixFiber.inner_mul_right, MatrixFiber.inner_mul_left, MatrixFiber.transpose_transpose, mul_assoc]

end
end YangMillsUniqueness.Spatial.OrthogonalCoefficientAction
