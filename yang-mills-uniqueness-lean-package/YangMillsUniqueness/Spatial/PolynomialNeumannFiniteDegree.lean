import YangMillsUniqueness.Spatial.PolynomialNeumannLaplacian

/-!
# Finite-degree algebra for the polynomial Neumann problem

Removing the constant coefficient realizes the quotient by constants as a
concrete finite-dimensional subspace. The boundary forcing preserves each
degree bound. An explicit kernel statement for constant forcing therefore
implies surjectivity modulo constants, by finite-dimensional linear algebra.
The analytic kernel statement and integral compatibility are separate inputs
to this algebraic reduction, not assertions made by this module.
-/

namespace YangMillsUniqueness.Spatial.PolynomialNeumannFiniteDegree
noncomputable section
open MvPolynomial
open PolynomialNeumannAlgebra PolynomialNeumannLaplacian
set_option maxHeartbeats 1000000
variable {σ : Type*} [Fintype σ]

def dropConstant : Poly σ →ₗ[ℝ] Poly σ :=
  LinearMap.id - (monomial 0).comp (lcoeff ℝ 0)

omit [Fintype σ] in
theorem dropConstant_apply (p : Poly σ) : dropConstant p = p-C (coeff 0 p) := rfl

omit [Fintype σ] in
@[simp] theorem coeff_zero_dropConstant (p : Poly σ) : coeff 0 (dropConstant p) = 0 := by
  classical
  simp [dropConstant_apply, coeff]

omit [Fintype σ] in
theorem totalDegree_dropConstant_le (p : Poly σ) : (dropConstant p).totalDegree ≤ p.totalDegree := by
  rw [dropConstant_apply, sub_eq_add_neg, ← map_neg C]
  exact (totalDegree_add _ _).trans (max_le le_rfl ((totalDegree_C _).le.trans (Nat.zero_le _)))

def zeroConstantDegree (m : ℕ) : Submodule ℝ (DegreeSpace σ m) :=
  LinearMap.ker ((lcoeff ℝ 0).comp (restrictTotalDegree σ ℝ m).subtype)

abbrev Space (σ : Type*) [Fintype σ] (m : ℕ) := zeroConstantDegree (σ := σ) m

instance finiteDimensional (m : ℕ) : FiniteDimensional ℝ (Space σ m) := inferInstanceAs
  (FiniteDimensional ℝ (zeroConstantDegree (σ := σ) m))

def polynomial (m : ℕ) : Space σ m →ₗ[ℝ] Poly σ :=
  (restrictTotalDegree σ ℝ m).subtype.comp (zeroConstantDegree m).subtype

theorem polynomial_injective (m : ℕ) : Function.Injective (polynomial (σ := σ) m) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

theorem polynomial_zero_constant {m : ℕ} (Q : Space σ m) : coeff 0 (polynomial m Q) = 0 := Q.property

theorem polynomial_degree {m : ℕ} (Q : Space σ m) : (polynomial m Q).totalDegree ≤ m :=
  (mem_restrictTotalDegree σ m _).mp Q.val.property

def ofPolynomial {m : ℕ} (Q : Poly σ) (hQ : coeff 0 Q = 0) (hd : Q.totalDegree ≤ m) : Space σ m :=
  ⟨⟨Q, (mem_restrictTotalDegree σ m Q).mpr hd⟩, hQ⟩

@[simp] theorem polynomial_ofPolynomial {m : ℕ} (Q : Poly σ) (hQ : coeff 0 Q = 0) (hd : Q.totalDegree ≤ m) :
    polynomial m (ofPolynomial Q hQ hd) = Q := rfl

def forcing (r : ℝ) (m : ℕ) : Space σ m →ₗ[ℝ] Space σ m where
  toFun Q := ofPolynomial (dropConstant (boundaryForcing r (polynomial m Q)))
    (coeff_zero_dropConstant _) ((totalDegree_dropConstant_le _).trans
      ((totalDegree_boundaryForcing_le r _).trans (polynomial_degree Q)))
  map_add' Q P := by
    apply polynomial_injective m
    change dropConstant (boundaryForcing r (polynomial m (Q+P))) =
      polynomial m (_ + _)
    simp only [map_add]
    rfl
  map_smul' a Q := by
    apply polynomial_injective m
    change dropConstant (boundaryForcing r (polynomial m (a • Q))) = polynomial m (a • _)
    simp only [map_smul]
    rfl

theorem polynomial_forcing (r : ℝ) {m : ℕ} (Q : Space σ m) :
    polynomial m (forcing r m Q) = dropConstant (boundaryForcing r (polynomial m Q)) := rfl

theorem forcing_injective (r : ℝ) (m : ℕ)
    (hkernel : ∀ Q : Poly σ, coeff 0 Q = 0 → ∀ c : ℝ, boundaryForcing r Q = C c → Q = 0) :
    Function.Injective (forcing (σ := σ) r m) := by
  intro Q P he
  have hsub : forcing (σ := σ) r m (Q-P) = forcing r m Q - forcing r m P :=
    map_sub (forcing (σ := σ) r m) Q P
  have hzero : forcing (σ := σ) r m Q - forcing r m P = 0 :=
    (congrArg (fun X : Space σ m => X-forcing r m P) he).trans (sub_self (forcing r m P))
  have hd : forcing (σ := σ) r m (Q-P) = 0 := hsub.trans hzero
  have hz : dropConstant (boundaryForcing r (polynomial m (Q-P))) = 0 := by
    rw [← polynomial_forcing, hd, map_zero]
  have hk := hkernel (polynomial m (Q-P)) (polynomial_zero_constant _) _
    (sub_eq_zero.mp (by simpa only [dropConstant_apply] using hz))
  have hQP : Q-P = 0 := polynomial_injective m (hk.trans (map_zero (polynomial m)).symm)
  exact sub_eq_zero.mp hQP

theorem forcing_surjective (r : ℝ) (m : ℕ)
    (hkernel : ∀ Q : Poly σ, coeff 0 Q = 0 → ∀ c : ℝ, boundaryForcing r Q = C c → Q = 0) :
    Function.Surjective (forcing (σ := σ) r m) := by
  exact LinearMap.surjective_of_injective (K := ℝ) (V := Space σ m)
    (f := forcing (σ := σ) r m) (forcing_injective (σ := σ) r m hkernel)

theorem exists_forcing_modulo_constant (r : ℝ)
    (hkernel : ∀ Q : Poly σ, coeff 0 Q = 0 → ∀ c : ℝ, boundaryForcing r Q = C c → Q = 0)
    (f : Poly σ) : ∃ Q : Poly σ,
      coeff 0 Q = 0 ∧ Q.totalDegree ≤ f.totalDegree ∧ ∃ c : ℝ, boundaryForcing r Q = f+C c := by
  let m := f.totalDegree
  let target : Space σ m := ofPolynomial (dropConstant f) (coeff_zero_dropConstant f) (totalDegree_dropConstant_le f)
  obtain ⟨Q,hQ⟩ := forcing_surjective r m hkernel target
  have he : dropConstant (boundaryForcing r (polynomial m Q)) = dropConstant f := congrArg (polynomial m) hQ
  refine ⟨polynomial m Q, polynomial_zero_constant Q, polynomial_degree Q,
    coeff 0 (boundaryForcing r (polynomial m Q))-coeff 0 f, ?_⟩
  calc
    _ = dropConstant (boundaryForcing r (polynomial m Q)) + C (coeff 0 (boundaryForcing r (polynomial m Q))) := by
      rw [dropConstant_apply]; abel
    _ = dropConstant f + C (coeff 0 (boundaryForcing r (polynomial m Q))) := congrArg (fun p => p+_) he
    _ = _ := by rw [dropConstant_apply, map_sub]; abel

end
end YangMillsUniqueness.Spatial.PolynomialNeumannFiniteDegree
