import YangMillsUniqueness.Spatial.GaugeGradientBound

/-!
# Orthogonal multiplication in every genuine Lp coefficient space

The Euclidean coefficient norm is preserved by left and right
orthogonal multiplication. The actual first-order gauge expression is
therefore constructed in Lp with norm bounded by the sum of the two
connection norms. This applies in particular at the critical exponent
four and has no matrix-rank factor.
-/

namespace YangMillsUniqueness.Spatial.OrthogonalLpAction

noncomputable section
open MeasureTheory Geometry Filter
open scoped ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {rank : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞}

variable {Q R : X → MatrixFiber rank}
    (hQm : AEStronglyMeasurable Q μ) (hRm : AEStronglyMeasurable R μ)
    (hQ : ∀ᵐ x ∂μ, Q x * MatrixFiber.transpose (Q x) = 1)
    (hR : ∀ᵐ x ∂μ, R x * MatrixFiber.transpose (R x) = 1)

include hQm hRm hQ hR in
theorem memLp_action (B : Lp (CoefficientFiber rank) p μ) :
    MemLp (fun x => GaugeForcing.action (Q x) (R x) (B x)) p μ := by
  have hm := GaugeForcing.continuous_action.comp_aestronglyMeasurable
    ((hQm.prodMk (Lp.aestronglyMeasurable B)).prodMk hRm)
  refine (Lp.memLp B).congr_norm hm ?_
  filter_upwards [hQ, hR] with x hx hy
  exact (GaugeForcing.norm_action (Q x) (R x) (B x) hx hy).symm

def action (B : Lp (CoefficientFiber rank) p μ) : Lp (CoefficientFiber rank) p μ :=
  (memLp_action hQm hRm hQ hR B).toLp (fun x => GaugeForcing.action (Q x) (R x) (B x))

theorem action_ae (B : Lp (CoefficientFiber rank) p μ) :
    action hQm hRm hQ hR B =ᵐ[μ] fun x => GaugeForcing.action (Q x) (R x) (B x) :=
  MemLp.coeFn_toLp _

theorem norm_action (B : Lp (CoefficientFiber rank) p μ) : ‖action hQm hRm hQ hR B‖ = ‖B‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [action_ae hQm hRm hQ hR B, hQ, hR] with x hx hqx hrx
  rw [hx, GaugeForcing.norm_action (Q x) (R x) (B x) hqx hrx]

variable {S : X → MatrixFiber rank} (hSm : AEStronglyMeasurable S μ)
    (hS : ∀ᵐ x ∂μ, S x * MatrixFiber.transpose (S x) = 1)

private theorem one_orthogonal : ∀ᵐ _x : X ∂μ, (1 : MatrixFiber rank)*MatrixFiber.transpose 1 = 1 :=
  Eventually.of_forall (fun _ => by simp only [MatrixFiber.transpose_one, mul_one])

def left (a : Lp (CoefficientFiber rank) p μ) : Lp (CoefficientFiber rank) p μ :=
  action (MatrixFiber.transposeL.continuous.comp_aestronglyMeasurable hSm) aestronglyMeasurable_const
    (hS.mono fun x hx => GaugeGradientBound.transpose_orthogonal (S x) hx) one_orthogonal a

def right (A : Lp (CoefficientFiber rank) p μ) : Lp (CoefficientFiber rank) p μ :=
  action aestronglyMeasurable_const hSm one_orthogonal hS A

theorem left_ae (a : Lp (CoefficientFiber rank) p μ) :
    ∀ᵐ x ∂μ, ∀ i, left hSm hS a x i = S x*a x i := by
  filter_upwards [action_ae
    (MatrixFiber.transposeL.continuous.comp_aestronglyMeasurable hSm) aestronglyMeasurable_const
      (hS.mono fun x hx => GaugeGradientBound.transpose_orthogonal (S x) hx) one_orthogonal a] with x hx
  intro i
  change left hSm hS a x = _ at hx
  rw [hx, GaugeForcing.action_apply, MatrixFiber.transposeL_apply, MatrixFiber.transpose_transpose, mul_one]

theorem right_ae (A : Lp (CoefficientFiber rank) p μ) :
    ∀ᵐ x ∂μ, ∀ i, right hSm hS A x i = A x i*S x := by
  filter_upwards [action_ae aestronglyMeasurable_const hSm one_orthogonal hS A] with x hx
  intro i
  change right hSm hS A x = _ at hx
  rw [hx, GaugeForcing.action_apply, MatrixFiber.transpose_one, one_mul]

theorem norm_left (a : Lp (CoefficientFiber rank) p μ) : ‖left hSm hS a‖ = ‖a‖ :=
  norm_action _ _ _ _ _

theorem norm_right (A : Lp (CoefficientFiber rank) p μ) : ‖right hSm hS A‖ = ‖A‖ :=
  norm_action _ _ _ _ _

def firstOrder (A a : Lp (CoefficientFiber rank) p μ) : Lp (CoefficientFiber rank) p μ :=
  left hSm hS a - right hSm hS A

theorem firstOrder_ae (A a : Lp (CoefficientFiber rank) p μ) :
    ∀ᵐ x ∂μ, ∀ i, firstOrder hSm hS A a x i = S x*a x i - A x i*S x := by
  filter_upwards [Lp.coeFn_sub (left hSm hS a) (right hSm hS A), left_ae hSm hS a,
    right_ae hSm hS A] with x hx hl hr
  intro i
  change firstOrder hSm hS A a x = _ at hx
  rw [hx]
  exact congrArg₂ (· - ·) (hl i) (hr i)

theorem norm_firstOrder_le [Fact (1 ≤ p)] (A a : Lp (CoefficientFiber rank) p μ) :
    ‖firstOrder hSm hS A a‖ ≤ ‖a‖+‖A‖ :=
  (norm_sub_le _ _).trans_eq (by rw [norm_left, norm_right])

end
end YangMillsUniqueness.Spatial.OrthogonalLpAction
