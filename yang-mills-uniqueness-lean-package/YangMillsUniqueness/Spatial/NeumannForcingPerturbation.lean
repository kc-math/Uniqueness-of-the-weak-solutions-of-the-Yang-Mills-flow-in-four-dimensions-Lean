import YangMillsUniqueness.Spatial.NeumannHessianOperator
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Actual inversion of small operators on compatible Neumann forcing

The mean-zero forcing space is the closed kernel of the actual matrix
integral, so it is complete. A geometric series constructs the inverse
of I-P there. The exact equation, both inverse identities and quantitative
norm bound are proved. Concrete differential coefficient maps must still
prove that their output has zero integral before using this construction.
-/

namespace YangMillsUniqueness.Spatial.NeumannForcingPerturbation
noncomputable section
open MeasureTheory Geometry Set Metric
open WeakCoulombAlignment NeumannHessianOperator
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable (rank : ℕ) (r : ℝ)

theorem compatibleForcing_isClosed : IsClosed (compatibleForcing rank r : Set (NeumannSmoothIdentification.Value rank 0 r)) :=
  ContinuousLinearMap.isClosed_ker (NeumannBoundaryData.integralL (domainMeasure (ball (0 : Domain) r)))

instance forcing_completeSpace : CompleteSpace (Forcing rank r) :=
  (compatibleForcing_isClosed rank r).completeSpace_coe

abbrev Perturbation (rank : ℕ) (r : ℝ) := Forcing rank r →L[ℝ] Forcing rank r

def equation (P : Perturbation rank r) : Perturbation rank r := 1-P

def equivalence (P : Perturbation rank r) (hP : ‖P‖ < 1) : Forcing rank r ≃L[ℝ] Forcing rank r :=
  ContinuousLinearEquiv.ofUnit (Units.oneSub P hP)

def inverse (P : Perturbation rank r) (hP : ‖P‖ < 1) : Perturbation rank r :=
  (equivalence rank r P hP).symm.toContinuousLinearMap

theorem inverse_spec (P : Perturbation rank r) (hP : ‖P‖ < 1) (f : Forcing rank r) :
    equation rank r P (inverse rank r P hP f) = f :=
  (equivalence rank r P hP).apply_symm_apply f

theorem inverse_equation (P : Perturbation rank r) (hP : ‖P‖ < 1) (g : Forcing rank r) :
    inverse rank r P hP (equation rank r P g) = g :=
  (equivalence rank r P hP).symm_apply_apply g

theorem inverse_sub (P : Perturbation rank r) (hP : ‖P‖ < 1) (f : Forcing rank r) :
    inverse rank r P hP f - P (inverse rank r P hP f) = f := inverse_spec rank r P hP f

theorem norm_inverse_apply_le (P : Perturbation rank r) (hP : ‖P‖ < 1) (f : Forcing rank r) :
    ‖inverse rank r P hP f‖ ≤ (1/(1-‖P‖))*‖f‖ := by
  let g := inverse rank r P hP f
  have he : g = f+P g := by
    have h := inverse_sub rank r P hP f
    change g-P g = f at h
    exact (sub_eq_iff_eq_add.mp h)
  have hn : ‖g‖ ≤ ‖f‖+‖P‖*‖g‖ := by
    calc
      _ = ‖f+P g‖ := congrArg norm he
      _ ≤ ‖f‖+‖P g‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right (P.le_opNorm g) _
  have hk : 0 < 1-‖P‖ := by linarith
  change ‖g‖ ≤ _
  rw [div_mul_eq_mul_div, one_mul]
  exact (le_div_iff₀ hk).mpr (by nlinarith)

theorem norm_inverse_le (P : Perturbation rank r) (hP : ‖P‖ < 1) :
    ‖inverse rank r P hP‖ ≤ 1/(1-‖P‖) := by
  have hk : 0 < 1-‖P‖ := by linarith
  exact ContinuousLinearMap.opNorm_le_bound _ (le_of_lt (div_pos (by norm_num) hk))
    (norm_inverse_apply_le rank r P hP)

end
end YangMillsUniqueness.Spatial.NeumannForcingPerturbation
