import YangMillsUniqueness.Spatial.PolynomialNeumannCalculus
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The actual polynomial Laplacian and its degree-controlled boundary family

The finite sum of formal second partial derivatives is a real linear map.
Its evaluation is the actual coordinate Laplacian. Two derivatives lower
the total degree by two, so the polynomial Neumann boundary construction
preserves the degree bound after applying the Laplacian.
-/

namespace YangMillsUniqueness.Spatial.PolynomialNeumannLaplacian

noncomputable section
open MvPolynomial Geometry
open PolynomialNeumannAlgebra PolynomialNeumannCalculus WeakCoulombAlignment
open scoped BigOperators
set_option maxHeartbeats 1000000

variable {σ : Type*} [Fintype σ]

def laplacian : Poly σ →ₗ[ℝ] Poly σ :=
  ∑ i : σ, (pderiv i).toLinearMap.comp (pderiv i).toLinearMap

theorem laplacian_apply (p : Poly σ) : laplacian p = ∑ i : σ, pderiv i (pderiv i p) := by
  simp only [laplacian, LinearMap.sum_apply, LinearMap.comp_apply]
  rfl

omit [Fintype σ] in
theorem totalDegree_pderiv_le (p : Poly σ) (i : σ) :
    (pderiv i p).totalDegree ≤ p.totalDegree-1 := by
  classical
  have he : pderiv i p = ∑ d ∈ p.support, pderiv i (monomial d (coeff d p)) := by
    conv_lhs => rw [p.as_sum]
    exact map_sum (pderiv i) _ _
  rw [he]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [pderiv_monomial]
  by_cases hz : d i = 0
  · simp only [hz, Nat.cast_zero, mul_zero, monomial_zero, totalDegree_zero]
    exact Nat.zero_le _
  · have hsum := congrArg Finsupp.degree (Finsupp.sub_add_single_one_cancel hz)
    rw [map_add, Finsupp.degree_single] at hsum
    have hdeg : d.degree ≤ p.totalDegree := le_totalDegree hd
    have hm := totalDegree_monomial_le (d-Finsupp.single i 1) (coeff d p * (d i : ℝ))
    change _ ≤ (d-Finsupp.single i 1).degree at hm
    omega

theorem totalDegree_laplacian_le (p : Poly σ) : (laplacian p).totalDegree ≤ p.totalDegree-2 := by
  rw [laplacian_apply]
  apply totalDegree_finsetSum_le
  intro i _
  have h₁ := totalDegree_pderiv_le p i
  have h₂ := totalDegree_pderiv_le (pderiv i p) i
  omega

def boundaryForcing (r : ℝ) : Poly σ →ₗ[ℝ] Poly σ := laplacian.comp (boundaryPrimitiveL r)

theorem boundaryForcing_apply (r : ℝ) (Q : Poly σ) :
    boundaryForcing r Q = laplacian (boundaryPrimitive r Q) := rfl

theorem totalDegree_boundaryForcing_le (r : ℝ) (Q : Poly σ) :
    (boundaryForcing r Q).totalDegree ≤ Q.totalDegree := by
  have h₁ := totalDegree_laplacian_le (boundaryPrimitive r Q)
  have h₂ := totalDegree_boundaryPrimitive_le r Q
  change (laplacian (boundaryPrimitive r Q)).totalDegree ≤ _
  omega

abbrev DegreeSpace (σ : Type*) (m : ℕ) := restrictTotalDegree σ ℝ m

instance degreeSpace_finite (m : ℕ) : FiniteDimensional ℝ (DegreeSpace σ m) := inferInstance

def degreeForcing (r : ℝ) (m : ℕ) : DegreeSpace σ m →ₗ[ℝ] DegreeSpace σ m :=
  (boundaryForcing r).restrict (by
    intro Q hQ
    exact (mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_boundaryForcing_le r Q).trans ((mem_restrictTotalDegree _ _ _).mp hQ)))

theorem testDerivative_realize (p : Poly (Fin 4)) (x : Domain) (i : Fin 4) :
    testDerivative (realize p) x i = realize (pderiv i p) x := by
  rw [testDerivative, realize, (hasFDerivAt_evaluate coordinates p x).fderiv]
  change (∑ j : Fin 4, evaluate coordinates (pderiv j p) x • coordinates j) (EuclideanSpace.single i 1) = _
  simp only [sum_apply, smul_apply, smul_eq_mul]
  simp [coordinates, PiLp.proj_apply, PiLp.single_apply, realize]

theorem realize_laplacian (p : Poly (Fin 4)) (x : Domain) :
    realize (laplacian p) x = ∑ i : Fin 4,
      testDerivative (fun y => testDerivative (realize p) y i) x i := by
  have he (i : Fin 4) : (fun y => testDerivative (realize p) y i) = realize (pderiv i p) :=
    funext fun y => testDerivative_realize p y i
  simp_rw [he, testDerivative_realize]
  rw [laplacian_apply]
  exact map_sum (MvPolynomial.eval (fun i => coordinates i x)) _ _

end
end YangMillsUniqueness.Spatial.PolynomialNeumannLaplacian
