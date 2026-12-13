import YangMillsUniqueness.Spatial.SmoothBallSobolev
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# An actual bounded Neumann inverse for every energy-space functional

Lax--Milgram constructs a two-sided bounded inverse on the concrete
mean-zero weak Sobolev graph. Its input is an arbitrary continuous linear
functional, not a supplied divergence representation. The explicit norm
bound follows from the proved graph coercivity. This is an H1 inverse;
W2,p elliptic regularity is not assumed or concluded.
-/

namespace YangMillsUniqueness.Spatial.NeumannFunctionalInverse

noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment WeakSobolevClosed WeakSobolevNeumann
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]
    {P C : ℝ} (hP : MeanZeroPoincare (rank := rank) U P) (hP₀ : 0 ≤ P)
    (hS : StrongCriticalBound (rank := rank) U C) (hC : 0 ≤ C)

def equivalence (a : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (ha : 2*C*‖a‖ < 1) : MeanZeroSpace (rank := rank) U ≃L[ℝ] MeanZeroSpace (rank := rank) U :=
  (form_isCoercive U hP hP₀ hS hC a ha).continuousLinearEquivOfBilin

theorem equivalence_inner (a : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (ha : 2*C*‖a‖ < 1) (z w : MeanZeroSpace (rank := rank) U) :
    inner ℝ (equivalence U hP hP₀ hS hC a ha z) w = form U hS hC a z w :=
  IsCoercive.continuousLinearEquivOfBilin_apply _ _ _

def inverse (a : Lp (CoefficientFiber rank) 4 (domainMeasure U)) (ha : 2*C*‖a‖ < 1) :
    StrongDual ℝ (MeanZeroSpace (rank := rank) U) →L[ℝ] MeanZeroSpace (rank := rank) U :=
  (equivalence U hP hP₀ hS hC a ha).symm.toContinuousLinearMap.comp
    (InnerProductSpace.toDual ℝ (MeanZeroSpace (rank := rank) U)).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem inverse_spec (a : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (ha : 2*C*‖a‖ < 1) (f : StrongDual ℝ (MeanZeroSpace (rank := rank) U))
    (w : MeanZeroSpace (rank := rank) U) :
    form U hS hC a (inverse U hP hP₀ hS hC a ha f) w = f w := by
  rw [← equivalence_inner U hP hP₀ hS hC a ha]
  change inner ℝ ((equivalence U hP hP₀ hS hC a ha)
    ((equivalence U hP hP₀ hS hC a ha).symm ((InnerProductSpace.toDual ℝ _).symm f))) w = _
  rw [ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply]

theorem inverse_unique (a : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (ha : 2*C*‖a‖ < 1) (f : StrongDual ℝ (MeanZeroSpace (rank := rank) U))
    {z : MeanZeroSpace (rank := rank) U} (hz : ∀ w, form U hS hC a z w = f w) :
    z = inverse U hP hP₀ hS hC a ha f := by
  apply (equivalence U hP hP₀ hS hC a ha).injective
  apply ext_inner_right ℝ
  intro w
  rw [equivalence_inner U hP hP₀ hS hC a ha, equivalence_inner U hP hP₀ hS hC a ha,
    hz, inverse_spec]

theorem inverse_form (a : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (ha : 2*C*‖a‖ < 1) (z : MeanZeroSpace (rank := rank) U) :
    inverse U hP hP₀ hS hC a ha (form U hS hC a z) = z :=
  (inverse_unique U hP hP₀ hS hC a ha _ (fun _ => rfl)).symm

theorem norm_solution_le (a : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (ha : 2*C*‖a‖ < 1) (f : StrongDual ℝ (MeanZeroSpace (rank := rank) U)) :
    ‖inverse U hP hP₀ hS hC a ha f‖ ≤ ((1+P^2)/(1-2*C*‖a‖))*‖f‖ := by
  let z := inverse U hP hP₀ hS hC a ha f
  have hk : 0 < 1-2*C*‖a‖ := by linarith
  have hd : 0 < 1+P^2 := by positivity
  have hco := form_gradient_coercivity U hS hC a z
  have hgraph := graph_norm_le_gradient U hP hP₀ z
  have hf : form U hS hC a z z ≤ ‖f‖*‖z‖ := by
    rw [inverse_spec]
    exact (le_abs_self _).trans (f.le_opNorm z)
  have he : (1-2*C*‖a‖)*‖z‖^2 ≤ (1+P^2)*(‖f‖*‖z‖) := by
    have h₁ := mul_le_mul_of_nonneg_left hgraph hk.le
    have h₂ := mul_le_mul_of_nonneg_left (hco.trans hf) hd.le
    nlinarith
  by_cases hz : ‖z‖ = 0
  · change ‖z‖ ≤ _
    rw [hz]
    positivity
  · have hpos := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
    have hlin : (1-2*C*‖a‖)*‖z‖ ≤ (1+P^2)*‖f‖ := by
      apply (mul_le_mul_iff_left₀ hpos).mp
      nlinarith [he]
    change ‖z‖ ≤ _
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hk).mpr (by nlinarith [hlin])

theorem norm_inverse_le (a : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (ha : 2*C*‖a‖ < 1) :
    ‖inverse U hP hP₀ hS hC a ha‖ ≤ (1+P^2)/(1-2*C*‖a‖) := by
  have hk : 0 < 1-2*C*‖a‖ := by linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  exact norm_solution_le U hP hP₀ hS hC a ha

end
end YangMillsUniqueness.Spatial.NeumannFunctionalInverse
