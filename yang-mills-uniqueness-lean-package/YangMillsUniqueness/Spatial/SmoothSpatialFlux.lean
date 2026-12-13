import YangMillsUniqueness.Geometry.MetricCoulombFlux
import YangMillsUniqueness.Spatial.WeightedThirdNeumannFlux
import YangMillsUniqueness.Spatial.WeakBallPoincare
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! Actual smooth spatial flux on every Lp coefficient space, with
constructed compact multiplier bounds. Pointwise positive ellipticity
gives coercivity and uniqueness on the actual mean-zero H1 graph. -/

namespace YangMillsUniqueness.Spatial.SmoothSpatialFlux
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakSobolevClosed WeakSobolevNeumann
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (hr : 0 < r)

def window : NonlinearChartMeasure.Window where
  chart := OpenPartialHomeomorph.refl Domain
  smooth := contDiffOn_id
  inverse_smooth := contDiffOn_id
  K := closedBall (0 : Domain) r
  compact := isCompact_closedBall _ _
  nonempty := ⟨0,mem_closedBall_self hr.le⟩
  compact_source := subset_univ _
  U := ball (0 : Domain) r
  open_patch := isOpen_ball
  patch_compact := ball_subset_closedBall

def field (B : Fin 4 → Fin 4 → Domain → ℝ) (x : Domain) : CoefficientFiber rank →L[ℝ] CoefficientFiber rank :=
  MetricCoulombFlux.matrixAction (fun j i => B i j x)

theorem field_apply (B : Fin 4 → Fin 4 → Domain → ℝ) (x : Domain) (A : CoefficientFiber rank) (i : Fin 4) :
    field B x A i = ∑ j : Fin 4, B i j x • A j := rfl

variable (B : Fin 4 → Fin 4 → Domain → ℝ) (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (B i j))

include hB in
theorem field_continuous : Continuous (field (rank := rank) B) :=
  MetricCoulombFlux.continuous_matrixAction.comp
    (continuous_pi fun j => continuous_pi fun i => (hB i j).continuous)

def flux (q : ℝ≥0∞) [Fact (1 ≤ q)] : Lp (CoefficientFiber rank) q (domainMeasure (ball (0 : Domain) r)) →L[ℝ]
    Lp (CoefficientFiber rank) q (domainMeasure (ball (0 : Domain) r)) :=
  CompactChartOperator.multiplyL (window hr) (field B) (field_continuous B hB).continuousOn q

def bound : ℝ := CompactChartOperator.bound (window hr) (field (rank := rank) B)

theorem flux_ae (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Lp (CoefficientFiber rank) q (domainMeasure (ball (0 : Domain) r))) :
    flux hr B hB q A =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => field B x (A x) :=
  CompactChartOperator.multiply_ae (window hr) (field B) (field_continuous B hB).continuousOn q A

theorem norm_flux_le (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Lp (CoefficientFiber rank) q (domainMeasure (ball (0 : Domain) r))) :
    ‖flux hr B hB q A‖ ≤ bound (rank := rank) hr B*‖A‖ :=
  CompactChartOperator.norm_multiply_le (window hr) (field B) (field_continuous B hB).continuousOn q A

theorem weighted_gradient (z : ThirdNeumannOperator.Graph rank r) :
    flux hr B hB 2 (ThirdNeumannOperator.gradientTwo z) = WeightedThirdNeumannFlux.flux hr B hB z := by
  apply Lp.ext
  filter_upwards [flux_ae hr B hB 2 (ThirdNeumannOperator.gradientTwo z),
    FiniteMeasureThree.lower_ae _ (ThirdSobolevGraph.gradient (ball (0 : Domain) r) z),
    WeightedThirdNeumannFlux.flux_ae hr B hB z] with x hf hD hW
  rw [hf,hW,show ThirdNeumannOperator.gradientTwo z x = _ from hD]
  rfl

def form : MeanZeroSpace (rank := rank) (ball (0 : Domain) r) →L[ℝ]
    MeanZeroSpace (rank := rank) (ball (0 : Domain) r) →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp ((flux hr B hB 2).comp (gradient (ball (0 : Domain) r))) (gradient (ball (0 : Domain) r))

theorem form_apply (z w : MeanZeroSpace (rank := rank) (ball (0 : Domain) r)) :
    form hr B hB z w = inner ℝ (flux hr B hB 2 (gradient (ball (0 : Domain) r) z)) (gradient (ball (0 : Domain) r) w) := rfl

variable (lam : ℝ) (hlam : 0 < lam)
  (hpos : ∀ x ∈ ball (0 : Domain) r, ∀ A : CoefficientFiber rank,
    lam*‖A‖^2 ≤ inner ℝ (field B x A) A)

include hpos in
theorem gradient_coercivity (z : MeanZeroSpace (rank := rank) (ball (0 : Domain) r)) :
    lam*‖gradient (ball (0 : Domain) r) z‖^2 ≤ form hr B hB z z := by
  let D := gradient (ball (0 : Domain) r) z
  have hi : Integrable (fun x => ‖D x‖^2) (domainMeasure (ball (0 : Domain) r)) := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) D D
  calc
    _ = ∫ x, lam*‖D x‖^2 ∂domainMeasure (ball (0 : Domain) r) := by
      rw [HilbertArrayLp.norm_sq_eq_integral,integral_const_mul]
    _ ≤ ∫ x, inner ℝ (flux hr B hB 2 D x) (D x) ∂domainMeasure (ball (0 : Domain) r) := by
      apply integral_mono_ae (hi.const_mul lam) (L2.integrable_inner (flux hr B hB 2 D) D)
      filter_upwards [flux_ae hr B hB 2 D,ae_restrict_mem measurableSet_ball] with x hx hy
      rw [hx]
      exact hpos x hy (D x)
    _ = _ := (L2.inner_def _ _).symm

include hlam hpos in
theorem isCoercive : IsCoercive (form (rank := rank) hr B hB) := by
  have hd : 0 < 1+(8*r)^2 := by positivity
  refine ⟨lam/(1+(8*r)^2),div_pos hlam hd,?_⟩
  intro z
  calc
    _ = (lam/(1+(8*r)^2))*‖z‖^2 := by ring
    _ ≤ (lam/(1+(8*r)^2))*((1+(8*r)^2)*‖gradient (ball (0 : Domain) r) z‖^2) :=
      mul_le_mul_of_nonneg_left (graph_norm_le_gradient (ball (0 : Domain) r)
        (WeakBallPoincare.meanZeroPoincare_ball 0 hr) (by positivity) z) (div_pos hlam hd).le
    _ = lam*‖gradient (ball (0 : Domain) r) z‖^2 := by rw [← mul_assoc,div_mul_cancel₀ _ hd.ne']
    _ ≤ _ := gradient_coercivity hr B hB lam hpos z

include hlam hpos in
theorem eq_of_form_eq (z Z : MeanZeroSpace (rank := rank) (ball (0 : Domain) r))
    (he : ∀ w, form hr B hB z w = form hr B hB Z w) : z = Z := by
  let e := (isCoercive hr B hB lam hlam hpos).continuousLinearEquivOfBilin
  apply e.injective
  apply ext_inner_right ℝ
  intro w
  simpa only [e,IsCoercive.continuousLinearEquivOfBilin_apply] using he w

end
end YangMillsUniqueness.Spatial.SmoothSpatialFlux
