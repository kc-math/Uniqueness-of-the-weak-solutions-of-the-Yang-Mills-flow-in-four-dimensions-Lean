import YangMillsUniqueness.Geometry.MetricDensityPullback

/-! The exact one-form metric pairing under a genuine Piola transform.
The adjoint of the actual finite spatial matrix action is derived by
finite summation; the determinant and inverse factors then cancel. -/

namespace YangMillsUniqueness.Geometry.OneFormPiolaPairing
noncomputable section
open Spatial Spatial.WeakCoulombAlignment MetricDensityPullback
open scoped Matrix BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
variable {rank : ℕ}

theorem act_adjoint (C : Mat) (A B : CoefficientFiber rank) :
    inner ℝ (act C A) B=inner ℝ A (act Cᵀ B) := by
  calc
    _ = ∑ i : Fin 4,inner ℝ (act C A i) (B i) := PiLp.inner_apply _ _
    _ = ∑ i : Fin 4,inner ℝ (A i) (act Cᵀ B i) := by
      simp only [act_apply,sum_inner,real_inner_smul_left,inner_sum,real_inner_smul_right,Matrix.transpose_apply]
      rw [Finset.sum_comm]
    _ = _ := (PiLp.inner_apply _ _).symm

theorem pairing_pullback (C G : Mat) (hC : IsUnit C.det) (A B : CoefficientFiber rank) :
    inner ℝ (act (flux (pullback C G)) (act Cᵀ A)) (act Cᵀ B)=
      |C.det| * inner ℝ (act (flux G) A) B := by
  have hc : C⁻¹ᵀ*Cᵀ=1 := by
    rw [←Matrix.transpose_mul,Matrix.mul_nonsing_inv C hC,Matrix.transpose_one]
  rw [flux_pullback_field C G hC A,real_inner_smul_left,act_adjoint,←act_mul,hc,act_one]

end
end YangMillsUniqueness.Geometry.OneFormPiolaPairing
