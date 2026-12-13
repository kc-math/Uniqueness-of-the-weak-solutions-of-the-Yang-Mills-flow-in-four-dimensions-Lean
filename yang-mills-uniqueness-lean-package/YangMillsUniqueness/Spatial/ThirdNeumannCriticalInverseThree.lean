import YangMillsUniqueness.Spatial.ThirdNeumannInverseThree
import YangMillsUniqueness.Spatial.ThirdNeumannCompatibleDrift
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Constructed W2,3 Neumann inverse with a small actual L4 Coulomb drift

The constructed base inverse and genuine compatible L3 commutator give
an actual bounded correction on forcing. A geometric series inverts
one minus this correction. Both inverse identities, the literal strong
equation and the uniform Hessian bound with its perturbation factor are
proved. The nonlinear Coulomb differential is consequently an actual
continuous linear equivalence; no elliptic solver is a hypothesis.
-/

namespace YangMillsUniqueness.Spatial.ThirdNeumannCriticalInverseThree
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdNeumannOperator ThirdNeumannCompatibleDrift
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (hr : 0 < r)

def correction (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) :
    Forcing rank r →L[ℝ] Forcing rank r :=
  (drift hr a ha).comp (ThirdNeumannInverseThree.inverse hr)

def size (a : Coefficient rank r) : ℝ :=
  coefficientConstant (r := r)*‖ThirdNeumannInverseThree.inverse (rank := rank) hr‖*‖a‖

theorem size_nonneg (a : Coefficient rank r) : 0 ≤ size hr a :=
  mul_nonneg (mul_nonneg (coefficientConstant_nonneg hr)
    (norm_nonneg (ThirdNeumannInverseThree.inverse (rank := rank) hr))) (norm_nonneg a)

theorem norm_correction_le (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) :
    ‖correction hr a ha‖≤size hr a := by
  calc
    _ ≤ ‖drift hr a ha‖*‖ThirdNeumannInverseThree.inverse (rank := rank) hr‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (coefficientConstant (r := r)*‖a‖)*‖ThirdNeumannInverseThree.inverse (rank := rank) hr‖ :=
      mul_le_mul_of_nonneg_right (norm_drift_le hr a ha)
        (norm_nonneg (ThirdNeumannInverseThree.inverse (rank := rank) hr))
    _ = _ := by unfold size; ring

def forcingEquivalence (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size hr a<1) : Forcing rank r ≃L[ℝ] Forcing rank r :=
  ContinuousLinearEquiv.ofUnit (Units.oneSub (correction hr a ha) ((norm_correction_le hr a ha).trans_lt hs))

def effective (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size hr a<1) : Forcing rank r →L[ℝ] Forcing rank r :=
  (forcingEquivalence hr a ha hs).symm.toContinuousLinearMap

theorem effective_equation (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size hr a<1) (f : Forcing rank r) :
    effective hr a ha hs f-correction hr a ha (effective hr a ha hs f)=f :=
  (forcingEquivalence hr a ha hs).apply_symm_apply f

def equivalence (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size hr a<1) : ThirdNeumannOperator.Space rank hr ≃L[ℝ] Forcing rank r :=
  (ThirdNeumannInverseThree.equivalence hr).trans (forcingEquivalence hr a ha hs)

theorem equivalence_apply (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size hr a<1) (z : ThirdNeumannOperator.Space rank hr) :
    equivalence hr a ha hs z=equation hr a ha z := by
  change operator hr z-drift hr a ha (ThirdNeumannInverseThree.inverse hr (operator hr z)) =
    operator hr z-drift hr a ha z
  rw [ThirdNeumannInverseThree.inverse_operator]

def inverse (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size hr a<1) : Forcing rank r →L[ℝ] ThirdNeumannOperator.Space rank hr :=
  (ThirdNeumannInverseThree.inverse hr).comp (effective hr a ha hs)

theorem inverse_spec (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size hr a<1) (f : Forcing rank r) : equation hr a ha (inverse hr a ha hs f)=f := by
  change operator hr (ThirdNeumannInverseThree.inverse hr (effective hr a ha hs f))-
    drift hr a ha (ThirdNeumannInverseThree.inverse hr (effective hr a ha hs f))=f
  rw [ThirdNeumannInverseThree.inverse_spec]
  exact effective_equation hr a ha hs f

theorem inverse_equation (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size hr a<1) (z : ThirdNeumannOperator.Space rank hr) :
    inverse hr a ha hs (equation hr a ha z)=z := by
  apply (equivalence hr a ha hs).injective
  rw [equivalence_apply,equivalence_apply,inverse_spec]

theorem norm_effective_apply_le (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size hr a<1) (f : Forcing rank r) :
    ‖effective hr a ha hs f‖≤(1/(1-size hr a))*‖f‖ := by
  let g := effective hr a ha hs f
  have he : g=f+correction hr a ha g := sub_eq_iff_eq_add.mp (effective_equation hr a ha hs f)
  have hn : ‖g‖≤‖f‖+size hr a*‖g‖ := by
    calc
      _ = ‖f+correction hr a ha g‖ := congrArg norm he
      _ ≤ ‖f‖+‖correction hr a ha g‖ := norm_add_le _ _
      _ ≤ ‖f‖+size hr a*‖g‖ := add_le_add_right
        (((correction hr a ha).le_opNorm g).trans
          (mul_le_mul_of_nonneg_right (norm_correction_le hr a ha) (norm_nonneg g))) _
  have hk : 0<1-size hr a := by linarith
  change ‖g‖≤_
  rw [div_mul_eq_mul_div,one_mul]
  exact (le_div_iff₀ hk).mpr (by nlinarith)

theorem norm_hessian_inverse_le (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size hr a<1) (f : Forcing rank r) :
    ‖ThirdNeumannInverseThree.hessianOnDomain hr (inverse hr a ha hs f)‖≤
      (MatrixNeumannHessianThree.constant rank/(1-size hr a))*‖f‖ := by
  calc
    _ ≤ MatrixNeumannHessianThree.constant rank*‖effective hr a ha hs f‖ :=
      ThirdNeumannInverseThree.norm_hessian_inverse_le hr (effective hr a ha hs f)
    _ ≤ MatrixNeumannHessianThree.constant rank*((1/(1-size hr a))*‖f‖) :=
      mul_le_mul_of_nonneg_left (norm_effective_apply_le hr a ha hs f)
        (MatrixNeumannHessianThree.constant_nonneg rank)
    _ = _ := by ring

def nonlinearEquivalence (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size hr a<1) : ThirdNeumannOperator.Space rank hr ≃L[ℝ] Forcing rank r :=
  (equivalence hr a ha hs).trans (ContinuousLinearEquiv.neg ℝ)

theorem nonlinearEquivalence_apply (a : Coefficient rank r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : size hr a<1) (z : ThirdNeumannOperator.Space rank hr) :
    nonlinearEquivalence hr a ha hs z=NonlinearCoulombNeumann.linearization hr a z := by
  change -(equivalence hr a ha hs z)=NonlinearCoulombNeumann.linearization hr a z
  rw [equivalence_apply]
  exact (congrArg (fun L : ThirdNeumannOperator.Space rank hr →L[ℝ] Forcing rank r => L z)
    (nonlinear_linearization_eq_neg_equation hr a ha)).symm

end
end YangMillsUniqueness.Spatial.ThirdNeumannCriticalInverseThree
