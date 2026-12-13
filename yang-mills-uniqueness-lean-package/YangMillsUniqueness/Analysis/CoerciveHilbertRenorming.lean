import Mathlib.Analysis.InnerProductSpace.Adjoint
import YangMillsUniqueness.Analysis.WeakTimeDerivativeMap

/-! An actual positive inner product with two-sided diagonal bounds
produces a complete Hilbert norm on a separate copy of the original
complete space. The identity equivalence and both norm bounds are
constructed, without a topology or completeness contract. -/

namespace YangMillsUniqueness.CoerciveHilbertRenorming
noncomputable section
open Filter MeasureTheory
open scoped Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 600000
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

structure Data (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] where
  core : InnerProductSpace.Core ℝ H
  lower : ℝ
  upper : ℝ
  lower_pos : 0<lower
  upper_pos : 0<upper
  bounds : ∀ x, lower*‖x‖^2≤core.inner x x ∧ core.inner x x≤upper*‖x‖^2

def Space (_d : Data H) := H
variable (d : Data H)

def base (x : Space d) : H := x
def ofBase (x : H) : Space d := x
instance : AddCommGroup (Space d) := inferInstanceAs (AddCommGroup H)
instance : Module ℝ (Space d) := inferInstanceAs (Module ℝ H)

@[instance_reducible] def core : InnerProductSpace.Core ℝ (Space d) where
  inner x y := d.core.inner (base d x) (base d y)
  conj_inner_symm x y := d.core.conj_inner_symm _ _
  re_inner_nonneg x := d.core.re_inner_nonneg _
  add_left x y z := d.core.add_left _ _ _
  smul_left x y a := d.core.smul_left _ _ _
  definite x hx := by
    have hx0 : base d x=0 := d.core.definite _ hx
    exact hx0

instance : NormedAddCommGroup (Space d) := (core d).toNormedAddCommGroup
instance : InnerProductSpace ℝ (Space d) :=
  letI : InnerProductSpace.Core ℝ (Space d) := core d
  InnerProductSpace.ofCore inferInstance

theorem inner_eq (x y : Space d) : inner ℝ x y=d.core.inner (base d x) (base d y) := rfl

theorem norm_sq (x : Space d) : ‖x‖^2=d.core.inner (base d x) (base d x) :=
  (real_inner_self_eq_norm_sq x).symm

theorem norm_to_le (x : H) : ‖ofBase d x‖≤Real.sqrt d.upper*‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [norm_sq d (ofBase d x),mul_pow,Real.sq_sqrt d.upper_pos.le]
  exact (d.bounds x).2

theorem norm_from_le (x : Space d) : ‖base d x‖≤(Real.sqrt d.lower)⁻¹*‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))).mp
  rw [mul_pow,inv_pow,Real.sq_sqrt d.lower_pos.le,norm_sq d x]
  have h := (d.bounds (base d x)).1
  calc
    ‖base d x‖^2≤d.core.inner (base d x) (base d x)/d.lower :=
      (le_div_iff₀ d.lower_pos).mpr (by simpa only [mul_comm] using h)
    _ = _ := by rw [div_eq_mul_inv,mul_comm]

def toIntrinsic : H →L[ℝ] Space d :=
  ({ toFun := ofBase d, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : H →ₗ[ℝ] Space d).mkContinuous
    (Real.sqrt d.upper) (norm_to_le d)

def toOriginal : Space d →L[ℝ] H :=
  ({ toFun := base d, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : Space d →ₗ[ℝ] H).mkContinuous
    (Real.sqrt d.lower)⁻¹ (norm_from_le d)

def equivalence : H ≃L[ℝ] Space d where
  toFun := toIntrinsic d
  invFun := toOriginal d
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (toIntrinsic d).continuous
  continuous_invFun := (toOriginal d).continuous

instance [CompleteSpace H] : CompleteSpace (Space d) :=
  ((equivalence d).isUniformEmbedding.isUniformInducing.completeSpace_congr
    (equivalence d).surjective).mp inferInstance

theorem equivalence_inner (x y : H) :
    inner ℝ (equivalence d x) (equivalence d y)=d.core.inner x y := rfl

theorem weak_time_to {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (q : Data K) {A v : ℝ → K} {T : ℝ} (h : Model.HasWeakTimeDerivative A v T) :
    Model.HasWeakTimeDerivative (fun t => equivalence q (A t)) (fun t => equivalence q (v t)) T :=
  WeakTimeDerivativeMap.map (equivalence q).toContinuousLinearMap h

theorem weak_time_from {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (q : Data K) {A v : ℝ → Space q} {T : ℝ} (h : Model.HasWeakTimeDerivative A v T) :
    Model.HasWeakTimeDerivative (fun t => (equivalence q).symm (A t)) (fun t => (equivalence q).symm (v t)) T :=
  WeakTimeDerivativeMap.map (equivalence q).symm.toContinuousLinearMap h

end
end YangMillsUniqueness.CoerciveHilbertRenorming
