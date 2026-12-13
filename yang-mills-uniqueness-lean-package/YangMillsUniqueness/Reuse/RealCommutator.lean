/- Adapted from the existing ApproxYangMills project, snapshot 2026-11-10.
See REUSE_PROVENANCE.json for exact source hashes and extraction scope. -/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# The actual commutator is a continuous real bilinear map

Real linearity of multiplication is derived from its continuity and
additivity in the existing real topological vector-space structure. No
separate normed-algebra scalar structure is introduced. The ring norm bound
then constructs an actual continuous bilinear multiplication, and hence the
actual commutator as a continuous bilinear map.
-/

namespace YangMillsUniqueness.Reuse

noncomputable section

variable {V : Type*} [NormedRing V] [InnerProductSpace ℝ V]

private def leftMulAddHom (a : V) : V →+ V where
  toFun b := a * b
  map_zero' := mul_zero a
  map_add' b c := mul_add a b c

private def rightMulAddHom (b : V) : V →+ V where
  toFun a := a * b
  map_zero' := zero_mul b
  map_add' a c := add_mul a c b

/-- Continuity and additivity force multiplication to respect the actual
real scalar structure supplied by the inner product. -/
theorem mul_real_smul (a b : V) (r : ℝ) : a * (r • b) = r • (a * b) :=
  map_real_smul (leftMulAddHom a) (continuous_const.mul continuous_id) r b

theorem real_smul_mul (a b : V) (r : ℝ) : (r • a) * b = r • (a * b) :=
  map_real_smul (rightMulAddHom b) (continuous_id.mul continuous_const) r a

private def realMultiplicationLinear : V →ₗ[ℝ] V →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (fun a b : V => a * b)
    (fun a b c => add_mul a b c)
    (fun r a b => real_smul_mul a b r)
    (fun a b c => mul_add a b c)
    (fun r a b => mul_real_smul a b r)

/-- Actual multiplication as a continuous real bilinear operator. -/
def realMultiplication : V →L[ℝ] V →L[ℝ] V :=
  realMultiplicationLinear.mkContinuous₂ 1 (by
    intro a b
    change ‖a * b‖ ≤ 1 * ‖a‖ * ‖b‖
    simpa only [one_mul] using norm_mul_le a b)

@[simp] theorem realMultiplication_apply (a b : V) : realMultiplication a b = a * b := rfl

/-- The actual associative-algebra commutator, in the same real normed-space
structure as the coordinate equation. -/
def realCommutator : V →L[ℝ] V →L[ℝ] V :=
  realMultiplication (V := V) - (realMultiplication (V := V)).flip

@[simp] theorem realCommutator_apply (a b : V) : realCommutator a b = ⁅a, b⁆ := rfl

end

end YangMillsUniqueness.Reuse
