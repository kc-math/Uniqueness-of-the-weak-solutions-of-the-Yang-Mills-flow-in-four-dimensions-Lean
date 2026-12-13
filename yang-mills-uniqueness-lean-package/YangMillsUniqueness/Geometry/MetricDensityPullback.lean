import YangMillsUniqueness.Geometry.MetricCoulombFlux
import YangMillsUniqueness.Spatial.SmoothSpatialFlux

/-! Exact metric determinant, density and cometric-flux transformations.
Jacobians use conventional output/input matrix indices. The covector
identity is the pointwise Piola law needed for full weak normal transport;
it is derived from the literal pulled-back metric and matrix inverse. -/

namespace YangMillsUniqueness.Geometry.MetricDensityPullback
noncomputable section
open MeasureTheory Spatial Set Filter
open Spatial.WeakCoulombAlignment
open scoped Matrix BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

def pullback (C G : Mat) : Mat := Cᵀ*G*C
def density (G : Mat) : ℝ := Real.sqrt G.det
def flux (G : Mat) : Mat := density G • G⁻¹ᵀ

theorem flux_apply (G : Mat) (i j : Fin 4) : flux G i j=Real.sqrt G.det*G⁻¹ j i := rfl

theorem determinant_pullback (C G : Mat) : (pullback C G).det=C.det^2*G.det := by
  simp only [pullback,Matrix.det_mul,Matrix.det_transpose]
  ring

theorem density_pullback (C G : Mat) : density (pullback C G)=|C.det| * density G := by
  rw [density,determinant_pullback,Real.sqrt_mul (sq_nonneg C.det),Real.sqrt_sq_eq_abs]
  rfl

theorem inverse_pullback (C G : Mat) : (pullback C G)⁻¹=C⁻¹*G⁻¹*C⁻¹ᵀ := by
  simp only [pullback,Matrix.mul_inv_rev,← Matrix.transpose_nonsing_inv,Matrix.mul_assoc]

theorem flux_pullback (C G : Mat) :
    flux (pullback C G)=|C.det| • (C⁻¹*flux G*C⁻¹ᵀ) := by
  rw [flux,density_pullback,inverse_pullback]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,flux,smul_mul_assoc,mul_smul_comm,smul_smul,Matrix.mul_assoc]

theorem flux_pullback_covector (C G : Mat) (hC : IsUnit C.det) :
    flux (pullback C G)*Cᵀ=|C.det| • (C⁻¹*flux G) := by
  rw [flux_pullback,smul_mul_assoc,Matrix.mul_assoc]
  have he : C⁻¹ᵀ*Cᵀ=1 := by
    rw [← Matrix.transpose_mul,Matrix.mul_nonsing_inv C hC,Matrix.transpose_one]
  rw [he,Matrix.mul_one]

variable {rank : ℕ}

/-- Conventional matrix multiplication on the spatial coefficient index. -/
def act (C : Mat) : CoefficientFiber rank →L[ℝ] CoefficientFiber rank :=
  MetricCoulombFlux.matrixAction Cᵀ

theorem act_apply (C : Mat) (a : CoefficientFiber rank) (i : Fin 4) :
    act C a i=∑ j : Fin 4, C i j • a j := rfl

theorem act_mul (C D : Mat) (a : CoefficientFiber rank) : act (C*D) a=act C (act D a) := by
  apply PiLp.ext
  intro i
  simp only [act_apply,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]

theorem act_one (a : CoefficientFiber rank) : act 1 a=a := by
  apply PiLp.ext
  intro i
  simp only [act_apply,Matrix.one_apply,ite_smul,one_smul,zero_smul]
  simp

theorem act_smul (t : ℝ) (C : Mat) (a : CoefficientFiber rank) : act (t • C) a=t • act C a := by
  apply PiLp.ext
  intro i
  simp only [act_apply,Matrix.smul_apply,smul_eq_mul,PiLp.smul_apply,Finset.smul_sum,smul_smul]

theorem act_eq_spatialFlux (C : Mat) (x : Domain) (a : CoefficientFiber rank) :
    act C a=SmoothSpatialFlux.field (fun i j _ => C i j) x a := rfl

theorem flux_pullback_field (C G : Mat) (hC : IsUnit C.det) (a : CoefficientFiber rank) :
    act (flux (pullback C G)) (act Cᵀ a)=|C.det| • act C⁻¹ (act (flux G) a) := by
  rw [← act_mul,flux_pullback_covector C G hC,act_smul,act_mul]

end
end YangMillsUniqueness.Geometry.MetricDensityPullback
