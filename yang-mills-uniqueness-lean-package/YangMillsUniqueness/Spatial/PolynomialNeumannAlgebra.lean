import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Data.Real.Basic

/-!
# An explicit polynomial radial antiderivative

The Euler operator multiplies each monomial by its total degree. Dividing
each nonconstant monomial coefficient by that degree gives a linear radial
antiderivative with zero constant coefficient. The exact two composition
identities are proved. Multiplying a polynomial Q with Q(0)=0 by
(sum X_i^2-r^2) before this antiderivative gives an explicit polynomial
whose Euler derivative vanishes on the radius-r sphere.

These are polynomial algebra identities. Surjectivity of the polynomial
Neumann Laplacian and the analytic boundary inverse are separate results.
-/

namespace YangMillsUniqueness.Spatial.PolynomialNeumannAlgebra

noncomputable section
open MvPolynomial
open scoped BigOperators
set_option maxHeartbeats 1000000
variable {σ : Type*}

abbrev Poly (σ : Type*) := MvPolynomial σ ℝ

/-- Coefficients with the exponent-first argument order used in this development. -/
abbrev coeff (d : σ →₀ ℕ) (p : Poly σ) : ℝ := p.coeff d

@[simp] theorem coeff_add (d : σ →₀ ℕ) (p q : Poly σ) :
    coeff d (p+q) = coeff d p + coeff d q := by
  simp [coeff]

def euler : Poly σ →ₗ[ℝ] Poly σ :=
  (Finsupp.lsum ℝ (fun d : σ →₀ ℕ => (d.degree : ℝ) • monomial d)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

def primitive : Poly σ →ₗ[ℝ] Poly σ :=
  (Finsupp.lsum ℝ (fun d : σ →₀ ℕ => (d.degree : ℝ)⁻¹ • monomial d)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

@[simp] theorem euler_monomial (d : σ →₀ ℕ) (c : ℝ) :
    euler (monomial d c) = (d.degree : ℝ) • monomial d c := by
  change Finsupp.lsum ℝ _ (Finsupp.single d c) = _
  rw [Finsupp.lsum_single]
  rfl

@[simp] theorem primitive_monomial (d : σ →₀ ℕ) (c : ℝ) :
    primitive (monomial d c) = (d.degree : ℝ)⁻¹ • monomial d c := by
  change Finsupp.lsum ℝ _ (Finsupp.single d c) = _
  rw [Finsupp.lsum_single]
  rfl

theorem euler_eq_sum [Fintype σ] (p : Poly σ) : euler p = ∑ i : σ, X i * pderiv i p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
      rw [euler_monomial, Nat.cast_smul_eq_nsmul]
      exact (isHomogeneous_monomial c rfl).sum_X_mul_pderiv.symm
  | add p q hp hq =>
      simp only [map_add, mul_add, Finset.sum_add_distrib, hp, hq]

theorem coeff_primitive (p : Poly σ) (d : σ →₀ ℕ) :
    coeff d (primitive p) = (d.degree : ℝ)⁻¹ * coeff d p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
      rw [primitive_monomial]
      by_cases h : m = d
      · subst m
        simp
      · simp [coeff_monomial, h]
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq, mul_add]

@[simp] theorem coeff_zero_primitive (p : Poly σ) : coeff 0 (primitive p) = 0 := by
  rw [coeff_primitive]
  simp

theorem euler_primitive (p : Poly σ) : euler (primitive p) = p-C (coeff 0 p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
      rw [primitive_monomial, map_smul, euler_monomial]
      by_cases h : d = 0
      · subst d
        simp
      · have hd : (d.degree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ((Finsupp.degree_eq_zero_iff d).not.mpr h)
        rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
        simp [coeff_monomial, h]
  | add p q hp hq =>
      simp only [map_add, hp, hq, coeff_add]
      abel

theorem primitive_euler (p : Poly σ) : primitive (euler p) = p-C (coeff 0 p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
      rw [euler_monomial, map_smul, primitive_monomial]
      by_cases h : d = 0
      · subst d
        simp
      · have hd : (d.degree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ((Finsupp.degree_eq_zero_iff d).not.mpr h)
        rw [smul_smul, mul_inv_cancel₀ hd, one_smul]
        simp [coeff_monomial, h]
  | add p q hp hq =>
      simp only [map_add, hp, hq, coeff_add]
      abel

theorem support_primitive_subset (p : Poly σ) : (primitive p).support ⊆ p.support := by
  classical
  intro d hd
  apply MvPolynomial.mem_support_iff.mpr
  intro hz
  change coeff d p = 0 at hz
  have he := coeff_primitive p d
  rw [hz, mul_zero] at he
  exact (MvPolynomial.mem_support_iff.mp hd) he

theorem totalDegree_primitive_le (p : Poly σ) : (primitive p).totalDegree ≤ p.totalDegree :=
  totalDegree_le_of_support_subset (support_primitive_subset p)

theorem euler_injective_of_zero_constant {p q : Poly σ}
    (hp : coeff 0 p = 0) (hq : coeff 0 q = 0) (he : euler p = euler q) : p = q := by
  have h := congrArg primitive he
  simpa only [primitive_euler, hp, hq, map_zero, sub_zero] using h

variable [Fintype σ]

def radiusSquared : Poly σ := ∑ i : σ, (X i)^2

def boundaryPrimitive (r : ℝ) (Q : Poly σ) : Poly σ :=
  primitive ((radiusSquared-C (r^2))*Q)

def boundaryPrimitiveL (r : ℝ) : Poly σ →ₗ[ℝ] Poly σ where
  toFun := boundaryPrimitive r
  map_add' Q P := by simp only [boundaryPrimitive, mul_add, map_add]
  map_smul' a Q := by simp only [boundaryPrimitive, mul_smul_comm, map_smul, RingHom.id_apply]

@[simp] theorem coeff_zero_boundaryPrimitive (r : ℝ) (Q : Poly σ) : coeff 0 (boundaryPrimitive r Q) = 0 :=
  coeff_zero_primitive _

theorem totalDegree_radiusSquared_le : (radiusSquared (σ := σ)).totalDegree ≤ 2 :=
  totalDegree_finsetSum_le (fun i _ => (totalDegree_X_pow i 2).le)

theorem totalDegree_boundaryPrimitive_le (r : ℝ) (Q : Poly σ) :
    (boundaryPrimitive r Q).totalDegree ≤ Q.totalDegree+2 := by
  have hR : (radiusSquared (σ := σ)-C (r^2)).totalDegree ≤ 2 := by
    rw [sub_eq_add_neg, ← map_neg C]
    exact (totalDegree_add _ _).trans (max_le totalDegree_radiusSquared_le
      ((totalDegree_C (-(r^2))).le.trans (by norm_num)))
  exact (totalDegree_primitive_le _).trans ((totalDegree_mul _ _).trans (by omega))

theorem euler_boundaryPrimitive (r : ℝ) (Q : Poly σ) (hQ : coeff 0 Q = 0) :
    euler (boundaryPrimitive r Q) = (radiusSquared-C (r^2))*Q := by
  rw [boundaryPrimitive, euler_primitive]
  have hz : coeff 0 ((radiusSquared-C (r^2))*Q) = 0 := by
    change Q.coeff 0 = 0 at hQ
    change ((radiusSquared-C (r^2))*Q).coeff 0 = 0
    rw [← constantCoeff_eq, map_mul]
    simp only [constantCoeff_eq, hQ, mul_zero]
  rw [hz, map_zero, sub_zero]

theorem eval_euler_boundaryPrimitive (r : ℝ) (Q : Poly σ) (hQ : coeff 0 Q = 0)
    (x : σ → ℝ) (hx : ∑ i : σ, (x i)^2 = r^2) :
    (∑ i : σ, x i * MvPolynomial.eval x (pderiv i (boundaryPrimitive r Q))) = 0 := by
  have he := congrArg (MvPolynomial.eval x) (euler_boundaryPrimitive r Q hQ)
  rw [euler_eq_sum] at he
  simpa only [map_sum, map_mul, eval_X, map_sub, eval_C, radiusSquared, map_pow, hx,
    sub_self, zero_mul] using he

end
end YangMillsUniqueness.Spatial.PolynomialNeumannAlgebra
