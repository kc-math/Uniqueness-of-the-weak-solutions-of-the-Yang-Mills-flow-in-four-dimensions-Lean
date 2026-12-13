import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The genuine triangular block equivalence

An actual continuous linear equivalence in the second variable and an
actual parameter source map give the explicit invertible block operator
`(p,h) -> (p, source p + L h)`.
-/

namespace YangMillsUniqueness.Spatial.ParametricBlockEquivalence
noncomputable section
open scoped Topology
variable {P X Y : Type*}
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def block (source : P →L[ℝ] Y) (L : X ≃L[ℝ] Y) : (P × X) ≃L[ℝ] (P × Y) :=
  (ContinuousLinearEquiv.refl ℝ P).skewProd L source

theorem block_apply (source : P →L[ℝ] Y) (L : X ≃L[ℝ] Y) (z : P × X) :
    block source L z = (z.1,source z.1 + L z.2) := by
  simp only [block,ContinuousLinearEquiv.skewProd_apply,ContinuousLinearEquiv.refl_apply,add_comm]

theorem block_symm_apply (source : P →L[ℝ] Y) (L : X ≃L[ℝ] Y) (z : P × Y) :
    (block source L).symm z = (z.1,L.symm (z.2-source z.1)) := by
  simp only [block,ContinuousLinearEquiv.skewProd_symm_apply,ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.refl_apply]

theorem block_coe (source : P →L[ℝ] Y) (L : X ≃L[ℝ] Y) :
    (block source L : (P × X) →L[ℝ] (P × Y)) =
      (ContinuousLinearMap.fst ℝ P X).prod (source.coprod (L : X →L[ℝ] Y)) := by
  apply ContinuousLinearMap.ext
  intro z
  exact block_apply source L z

theorem block_strict_derivative {Φ : P × X → Y} (source : P →L[ℝ] Y) (L : X ≃L[ℝ] Y)
    (hΦ : HasStrictFDerivAt Φ (source.coprod (L : X →L[ℝ] Y)) (0,0)) :
    HasStrictFDerivAt (fun z : P × X => (z.1,Φ z))
      (block source L : (P × X) →L[ℝ] (P × Y)) (0,0) := by
  rw [block_coe]
  exact (ContinuousLinearMap.fst ℝ P X).hasStrictFDerivAt.prodMk hΦ

end
end YangMillsUniqueness.Spatial.ParametricBlockEquivalence
