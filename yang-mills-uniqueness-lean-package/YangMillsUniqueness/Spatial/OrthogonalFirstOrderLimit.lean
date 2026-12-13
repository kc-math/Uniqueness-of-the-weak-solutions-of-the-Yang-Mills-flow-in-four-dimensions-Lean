import YangMillsUniqueness.Spatial.OrthogonalCoefficientLimit

/-!
# Weak limits of the actual first-order gauge field

Orthogonal multiplication and its Hilbert adjoint pass bounded weak
connection coefficients through a strong gauge limit. The constructed
first-order field has the literal formula S a minus A S and the usual
rank-independent norm bound. Both connection fields may converge weakly.
-/

namespace YangMillsUniqueness.Spatial.OrthogonalFirstOrderLimit

noncomputable section
open MeasureTheory Geometry Filter
open OrthogonalCoefficientAction
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {rank : ℕ}
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

def one : Value (rank := rank) (μ := μ) :=
  ⟨Lp.const 2 μ (1 : MatrixFiber rank), by
    filter_upwards [Lp.coeFn_const 2 μ (1 : MatrixFiber rank)] with x hx
    rw [hx]
    simp only [Function.const_apply, MatrixFiber.transpose_one, mul_one]⟩

theorem one_ae : (one (rank := rank) (μ := μ)).val =ᵐ[μ] fun _ => (1 : MatrixFiber rank) :=
  Lp.coeFn_const 2 μ (1 : MatrixFiber rank)

def firstOrder (S : Value (rank := rank) (μ := μ)) (A a : Lp (CoefficientFiber rank) 2 μ) :
    Lp (CoefficientFiber rank) 2 μ := action (transpose S) one a-action one S A

theorem firstOrder_ae (S : Value (rank := rank) (μ := μ)) (A a : Lp (CoefficientFiber rank) 2 μ) :
    firstOrder S A a =ᵐ[μ] fun x => GaugeGradientBound.firstOrder (S.val x) (A x) (a x) := by
  filter_upwards [Lp.coeFn_sub (action (transpose S) one a) (action one S A),
    action_ae (transpose S) one a, action_ae one S A, transpose_ae S,
    one_ae (rank := rank) (μ := μ)] with x hx hl hr ht ho
  change (action (transpose S) one a-action one S A) x = _
  rw [hx]
  ext i
  change action (transpose S) one a x i-action one S A x i = _
  rw [hl i, hr i, ht, ho, MatrixFiber.transpose_transpose,
    MatrixFiber.transpose_one, mul_one, one_mul, GaugeGradientBound.firstOrder_apply]

theorem firstOrder_eq_gradientLp (S : Value (rank := rank) (μ := μ))
    (A a : Lp (CoefficientFiber rank) 2 μ) :
    firstOrder S A a = GaugeGradientBound.gradientLp (Lp.aestronglyMeasurable S.val) S.property A a :=
  Lp.ext ((firstOrder_ae S A a).trans (GaugeGradientBound.gradientLp_ae _ _ _ _).symm)

theorem norm_firstOrder_le (S : Value (rank := rank) (μ := μ))
    (A a : Lp (CoefficientFiber rank) 2 μ) : ‖firstOrder S A a‖ ≤ ‖a‖+‖A‖ := by
  rw [firstOrder_eq_gradientLp]
  exact GaugeGradientBound.norm_gradientLp_le _ _ _ _

theorem weak_firstOrder {ι : Type*} {l : Filter ι}
    {S : ι → Value (rank := rank) (μ := μ)} {S₀ : Value (rank := rank) (μ := μ)}
    {A a : ι → Lp (CoefficientFiber rank) 2 μ} {A₀ a₀ : Lp (CoefficientFiber rank) 2 μ} {C D : ℝ}
    (hS : Tendsto S l (𝓝 S₀))
    (hA : ∀ᶠ i in l, ‖A i‖ ≤ C) (ha : ∀ᶠ i in l, ‖a i‖ ≤ D)
    (hwA : ∀ Z : Lp (CoefficientFiber rank) 2 μ,
      Tendsto (fun i => inner ℝ (A i) Z) l (𝓝 (inner ℝ A₀ Z)))
    (hwa : ∀ Z : Lp (CoefficientFiber rank) 2 μ,
      Tendsto (fun i => inner ℝ (a i) Z) l (𝓝 (inner ℝ a₀ Z)))
    (Z : Lp (CoefficientFiber rank) 2 μ) :
    Tendsto (fun i => inner ℝ (firstOrder (S i) (A i) (a i)) Z) l
      (𝓝 (inner ℝ (firstOrder S₀ A₀ a₀) Z)) := by
  have hl := OrthogonalCoefficientLimit.weak_action
    ((continuous_transpose.tendsto S₀).comp hS) (tendsto_const_nhds (x := one)) ha hwa Z
  have hr := OrthogonalCoefficientLimit.weak_action
    (tendsto_const_nhds (x := one)) hS hA hwA Z
  simpa only [firstOrder, inner_sub_left, Function.comp_def] using hl.sub hr

end
end YangMillsUniqueness.Spatial.OrthogonalFirstOrderLimit
