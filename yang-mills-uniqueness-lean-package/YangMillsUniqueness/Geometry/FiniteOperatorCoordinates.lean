import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual

/-! A genuine finite expansion of every operator in rank-one maps.
The zero-dimensional case is included. -/

namespace YangMillsUniqueness.Geometry.FiniteOperatorCoordinates
noncomputable section
open scoped BigOperators
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {κ : Type*} [Fintype κ] (u : OrthonormalBasis κ ℝ V)

def rankOne (k : κ × κ) : V →L[ℝ] V := (innerSL ℝ (u k.2)).smulRight (u k.1)
def entryL (k : κ × κ) : (V →L[ℝ] V) →L[ℝ] ℝ :=
  (innerSL ℝ (u k.1)).comp (ContinuousLinearMap.apply ℝ V (u k.2))

theorem expansion (L : V →L[ℝ] V) (v : V) : ∑ k : κ × κ, entryL u k L • rankOne u k v = L v := by
  rw [Fintype.sum_prod_type]
  change (∑ a, ∑ b, inner ℝ (u a) (L (u b)) • (inner ℝ (u b) v • u a)) = L v
  simp only [smul_smul]
  simp_rw [mul_comm (inner ℝ _ (L _))]
  rw [Finset.sum_comm]
  simp_rw [← smul_smul, ← Finset.smul_sum, u.sum_repr']
  simpa only [map_sum, map_smul] using congrArg L (u.sum_repr' v)

end
end YangMillsUniqueness.Geometry.FiniteOperatorCoordinates
