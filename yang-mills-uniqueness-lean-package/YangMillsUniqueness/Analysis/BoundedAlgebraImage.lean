import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A complete algebra represented by its bounded left multiplications

An actual bounded associative bilinear product with a two-sided unit has
a closed image inside the Banach algebra of continuous endomorphisms.
Evaluation at the unit gives the continuous linear inverse. This supplies
an equivalent Banach-algebra realization without changing an existing
normed-space instance. Concrete applications must prove the product laws.
-/

namespace YangMillsUniqueness.BoundedAlgebraImage
noncomputable section
open scoped Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Product where
  mul : V →L[ℝ] V →L[ℝ] V
  unit : V
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  left_unit : ∀ x, mul unit x = x
  right_unit : ∀ x, mul x unit = x

variable {V} (d : Product V)

def algebra : Subalgebra ℝ (V →L[ℝ] V) where
  carrier := Set.range d.mul
  zero_mem' := ⟨0,map_zero d.mul⟩
  one_mem' := ⟨d.unit, ContinuousLinearMap.ext d.left_unit⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,map_add d.mul x y⟩
  mul_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨d.mul x y,ContinuousLinearMap.ext (d.assoc x y)⟩
  algebraMap_mem' s := ⟨s • d.unit, by
    ext x
    simp only [map_smul,smul_apply,d.left_unit,
      Algebra.algebraMap_eq_smul_one,one_apply_eq_self]⟩

def projection : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
  d.mul.comp (ContinuousLinearMap.apply ℝ V d.unit)

theorem algebra_isClosed : IsClosed (algebra d : Set (V →L[ℝ] V)) := by
  have he : (algebra d : Set (V →L[ℝ] V)) = {T | projection d T = T} := by
    ext T
    constructor
    · rintro ⟨x,rfl⟩
      change d.mul (d.mul x d.unit) = d.mul x
      rw [d.right_unit]
    · intro hT
      exact ⟨T d.unit,hT⟩
  rw [he]
  exact isClosed_eq (projection d).continuous continuous_id

instance algebra_completeSpace [CompleteSpace V] : CompleteSpace (algebra d) := (algebra_isClosed d).completeSpace_coe

def toAlgebra : V →L[ℝ] algebra d := d.mul.codRestrict (algebra d).toSubmodule (fun x => ⟨x,rfl⟩)
def fromAlgebra : algebra d →L[ℝ] V :=
  (ContinuousLinearMap.apply ℝ V d.unit).comp (algebra d).toSubmodule.subtypeL

@[simp] theorem from_to (x : V) : fromAlgebra d (toAlgebra d x) = x := d.right_unit x
@[simp] theorem to_from (T : algebra d) : toAlgebra d (fromAlgebra d T) = T := by
  apply Subtype.ext
  obtain ⟨x,hx⟩ := T.property
  change d.mul (T.val d.unit) = T.val
  rw [← hx,d.right_unit]

def equiv : V ≃L[ℝ] algebra d where
  toFun := toAlgebra d
  invFun := fromAlgebra d
  left_inv := from_to d
  right_inv := to_from d
  map_add' := map_add (toAlgebra d)
  map_smul' := map_smul (toAlgebra d)
  continuous_toFun := (toAlgebra d).continuous
  continuous_invFun := (fromAlgebra d).continuous

theorem to_mul (x y : V) : toAlgebra d (d.mul x y) = toAlgebra d x * toAlgebra d y := by
  apply Subtype.ext
  exact ContinuousLinearMap.ext (d.assoc x y)

@[simp] theorem from_one : fromAlgebra d 1 = d.unit := rfl

theorem from_mul (S T : algebra d) : fromAlgebra d (S*T) = d.mul (fromAlgebra d S) (fromAlgebra d T) := by
  apply (equiv d).injective
  change toAlgebra d (fromAlgebra d (S*T)) = toAlgebra d (d.mul (fromAlgebra d S) (fromAlgebra d T))
  rw [to_from,to_mul,to_from,to_from]

def exponential (x : V) : V := fromAlgebra d (NormedSpace.exp (toAlgebra d x))

theorem exponential_analytic [CompleteSpace V] (x : V) : AnalyticAt ℝ (exponential d) x := by
  have hto : AnalyticAt ℝ (toAlgebra d) x := (toAlgebra d).analyticAt x
  have hex : AnalyticAt ℝ NormedSpace.exp (toAlgebra d x) := NormedSpace.exp_analytic _
  have hfrom : AnalyticAt ℝ (fromAlgebra d) (NormedSpace.exp (toAlgebra d x)) :=
    (fromAlgebra d).analyticAt _
  exact (hfrom.comp hex).comp hto

@[simp] theorem exponential_zero : exponential d 0 = d.unit := by
  simp only [exponential,map_zero,NormedSpace.exp_zero,from_one]

def power (x : V) (n : ℕ) : V := fromAlgebra d ((toAlgebra d x)^n)

@[simp] theorem power_zero (x : V) : power d x 0 = d.unit := rfl
theorem power_succ (x : V) (n : ℕ) : power d x (n+1) = d.mul (power d x n) x := by
  simp only [power,pow_succ,from_mul,from_to]

theorem exponential_hasSum [CompleteSpace V] (x : V) :
    HasSum (fun n : ℕ => (n.factorial⁻¹ : ℝ) • power d x n) (exponential d x) := by
  exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (toAlgebra d x)).mapL (fromAlgebra d)

end
end YangMillsUniqueness.BoundedAlgebraImage
