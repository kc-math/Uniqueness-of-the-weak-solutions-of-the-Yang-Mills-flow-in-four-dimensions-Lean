import YangMillsUniqueness.Spatial.WeightedThirdNeumannBoundary
import YangMillsUniqueness.Spatial.ThirdNeumannInverseThree
import Mathlib.Analysis.Normed.Ring.Units

/-! A constructed W2,3 inverse for actual smooth, normal-adapted spatial
weights, under a quantitative smallness condition on their actual operator
defect. No boundary regularity or inverse is an input. Applying this to a
general metric still requires constructing normal-adapted coordinates. -/

namespace YangMillsUniqueness.Spatial.WeightedThirdNeumannInverse
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdNeumannOperator WeightedThirdNeumannBoundary
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (hr : 0 < r)
  (B : Fin 4 → Fin 4 → Domain → ℝ)
  (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (B i j))
  (weight : Domain → ℝ) (hweight : Continuous weight)
  (hn : NormalAdapted (r := r) B weight)

def defect : ThirdNeumannOperator.Space rank hr →L[ℝ] Forcing rank r :=
  WeightedThirdNeumannBoundary.operator hr B hB weight hweight hn - ThirdNeumannOperator.operator hr

def correction : Forcing rank r →L[ℝ] Forcing rank r :=
  (defect hr B hB weight hweight hn).comp (ThirdNeumannInverseThree.inverse hr)

def size : ℝ := ‖defect (rank := rank) hr B hB weight hweight hn‖ * ‖ThirdNeumannInverseThree.inverse (rank := rank) hr‖

theorem size_nonneg : 0 ≤ size (rank := rank) hr B hB weight hweight hn :=
  mul_nonneg (norm_nonneg (defect (rank := rank) hr B hB weight hweight hn))
    (norm_nonneg (ThirdNeumannInverseThree.inverse (rank := rank) hr))

theorem norm_correction_le :
    ‖correction (rank := rank) hr B hB weight hweight hn‖ ≤ size (rank := rank) hr B hB weight hweight hn :=
  ContinuousLinearMap.opNorm_comp_le _ _

variable (hs : size (rank := rank) hr B hB weight hweight hn < 1)

def forcingEquivalence : Forcing rank r ≃L[ℝ] Forcing rank r :=
  ContinuousLinearEquiv.ofUnit (Units.oneSub (-correction hr B hB weight hweight hn)
    (by rw [norm_neg]; exact (norm_correction_le hr B hB weight hweight hn).trans_lt hs))

theorem forcingEquivalence_apply (f : Forcing rank r) :
    forcingEquivalence hr B hB weight hweight hn hs f = f + correction hr B hB weight hweight hn f := by
  change f - (-correction hr B hB weight hweight hn f) = _
  exact sub_neg_eq_add _ _

def effective : Forcing rank r →L[ℝ] Forcing rank r :=
  (forcingEquivalence hr B hB weight hweight hn hs).symm.toContinuousLinearMap

theorem effective_equation (f : Forcing rank r) :
    effective hr B hB weight hweight hn hs f +
      correction hr B hB weight hweight hn (effective hr B hB weight hweight hn hs f) = f := by
  rw [← forcingEquivalence_apply hr B hB weight hweight hn hs]
  exact (forcingEquivalence hr B hB weight hweight hn hs).apply_symm_apply f

def equivalence : ThirdNeumannOperator.Space rank hr ≃L[ℝ] Forcing rank r :=
  (ThirdNeumannInverseThree.equivalence hr).trans (forcingEquivalence hr B hB weight hweight hn hs)

theorem equivalence_apply (z : ThirdNeumannOperator.Space rank hr) :
    equivalence hr B hB weight hweight hn hs z = WeightedThirdNeumannBoundary.operator hr B hB weight hweight hn z := by
  change forcingEquivalence hr B hB weight hweight hn hs (ThirdNeumannOperator.operator hr z) = _
  rw [forcingEquivalence_apply]
  change ThirdNeumannOperator.operator hr z + defect hr B hB weight hweight hn
    (ThirdNeumannInverseThree.inverse hr (ThirdNeumannOperator.operator hr z)) = _
  rw [ThirdNeumannInverseThree.inverse_operator]
  change _ + (WeightedThirdNeumannBoundary.operator hr B hB weight hweight hn z - ThirdNeumannOperator.operator hr z) = _
  abel

def inverse : Forcing rank r →L[ℝ] ThirdNeumannOperator.Space rank hr :=
  (ThirdNeumannInverseThree.inverse hr).comp (effective hr B hB weight hweight hn hs)

theorem inverse_spec (f : Forcing rank r) :
    WeightedThirdNeumannBoundary.operator hr B hB weight hweight hn (inverse hr B hB weight hweight hn hs f) = f := by
  rw [← equivalence_apply hr B hB weight hweight hn hs]
  change forcingEquivalence hr B hB weight hweight hn hs
    (ThirdNeumannOperator.operator hr (ThirdNeumannInverseThree.inverse hr (effective hr B hB weight hweight hn hs f))) = f
  rw [ThirdNeumannInverseThree.inverse_spec]
  exact (forcingEquivalence hr B hB weight hweight hn hs).apply_symm_apply f

theorem inverse_unique (f : Forcing rank r) (z : ThirdNeumannOperator.Space rank hr)
    (hz : WeightedThirdNeumannBoundary.operator hr B hB weight hweight hn z = f) :
    z = inverse hr B hB weight hweight hn hs f := by
  apply (equivalence hr B hB weight hweight hn hs).injective
  rw [equivalence_apply,equivalence_apply,hz,inverse_spec]

theorem inverse_operator (z : ThirdNeumannOperator.Space rank hr) :
    inverse hr B hB weight hweight hn hs (WeightedThirdNeumannBoundary.operator hr B hB weight hweight hn z) = z :=
  (inverse_unique hr B hB weight hweight hn hs _ z rfl).symm

theorem norm_effective_le (f : Forcing rank r) :
    ‖effective hr B hB weight hweight hn hs f‖ ≤ (1/(1-size (rank := rank) hr B hB weight hweight hn))*‖f‖ := by
  let g := effective hr B hB weight hweight hn hs f
  have he : g = f-correction hr B hB weight hweight hn g :=
    eq_sub_of_add_eq (effective_equation hr B hB weight hweight hn hs f)
  have hb : ‖g‖ ≤ ‖f‖ + size (rank := rank) hr B hB weight hweight hn * ‖g‖ := by
    calc
      _ = ‖f-correction hr B hB weight hweight hn g‖ := congrArg norm he
      _ ≤ ‖f‖+‖correction hr B hB weight hweight hn g‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add_right (((correction hr B hB weight hweight hn).le_opNorm g).trans
        (mul_le_mul_of_nonneg_right (norm_correction_le hr B hB weight hweight hn) (norm_nonneg g))) _
  have hk : 0 < 1-size (rank := rank) hr B hB weight hweight hn := by linarith
  change ‖g‖ ≤ _
  rw [div_mul_eq_mul_div,one_mul]
  exact (le_div_iff₀ hk).mpr (by nlinarith)

theorem norm_hessian_inverse_le (f : Forcing rank r) :
    ‖ThirdNeumannInverseThree.hessianOnDomain hr (inverse hr B hB weight hweight hn hs f)‖ ≤
      (MatrixNeumannHessianThree.constant rank/(1-size (rank := rank) hr B hB weight hweight hn))*‖f‖ := by
  calc
    _ ≤ MatrixNeumannHessianThree.constant rank * ‖effective hr B hB weight hweight hn hs f‖ :=
      ThirdNeumannInverseThree.norm_hessian_inverse_le hr _
    _ ≤ MatrixNeumannHessianThree.constant rank * ((1/(1-size (rank := rank) hr B hB weight hweight hn))*‖f‖) :=
      mul_le_mul_of_nonneg_left (norm_effective_le hr B hB weight hweight hn hs f)
        (MatrixNeumannHessianThree.constant_nonneg rank)
    _ = _ := by ring

theorem conormal_zero (f : Forcing rank r) :
    WeightedThirdNeumannFlux.conormal hr B hB (inverse hr B hB weight hweight hn hs f).val = 0 :=
  conormal_zero_of_normal_zero hr B hB weight hweight hn _ (normal_eq_zero hr _)

theorem full_variational (f : Forcing rank r) (w : SobolevTraceLinear.Space rank (0 : Domain) r) :
    inner ℝ (WeightedThirdNeumannFlux.flux hr B hB (inverse hr B hB weight hweight hn hs f).val)
      (SobolevTraceLinear.graphGradient w) =
      inner ℝ (FiniteMeasureThree.lower _ f.val) (SobolevTraceLinear.graphValue w) := by
  have hf : WeightedThirdNeumannSource.source B hB (inverse hr B hB weight hweight hn hs f).val = f.val :=
    congrArg Subtype.val (inverse_spec hr B hB weight hweight hn hs f)
  simpa only [hf] using WeightedThirdNeumannBoundary.full_variational hr B hB weight hweight hn
    (inverse hr B hB weight hweight hn hs f) w

end
end YangMillsUniqueness.Spatial.WeightedThirdNeumannInverse
