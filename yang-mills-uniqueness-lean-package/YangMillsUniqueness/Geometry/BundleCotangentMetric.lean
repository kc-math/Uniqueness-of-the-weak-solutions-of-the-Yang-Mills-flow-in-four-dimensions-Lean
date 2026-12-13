import YangMillsUniqueness.Geometry.BundleCoordinateGram
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Intrinsic cotangent metric is the inverse coordinate Gram matrix

The covectors are actual continuous coordinate functionals. Their Riesz
vectors, not a declared metric contract, have Gram matrix g inverse.
Consequently evaluation of a V-valued one-form on any orthonormal basis
has squared Hilbert--Schmidt norm given by the inverse-metric contraction.
-/

namespace YangMillsUniqueness.Geometry.BundleCotangentMetric
noncomputable section
open Bundle Set Spatial.WeakCoulombAlignment
open scoped BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [TopologicalSpace (TotalSpace Domain E)] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, InnerProductSpace ℝ (E b)] [∀ b, CompleteSpace (E b)] [FiberBundle Domain E]
  (e : Trivialization Domain (π Domain E)) [e.IsLinear ℝ]

def coform (b : B) (i : Fin 4) : E b →L[ℝ] ℝ :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i).comp (e.continuousLinearMapAt ℝ b)
def riesz (b : B) (i : Fin 4) : E b := (InnerProductSpace.toDual ℝ (E b)).symm (coform e b i)
def cometric (b : B) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.gram ℝ (riesz e b)

theorem riesz_inner (b : B) (i : Fin 4) (v : E b) :
    inner ℝ (riesz e b i) v = (e.continuousLinearMapAt ℝ b v) i :=
  InnerProductSpace.toDual_symm_apply

theorem coform_frame {b : B} (hb : b ∈ e.baseSet) (i j : Fin 4) :
    inner ℝ (riesz e b i) (BundleCoordinateGram.frame e b j) = if i = j then 1 else 0 := by
  rw [riesz_inner, BundleCoordinateGram.frame, e.continuousLinearMapAt_symmL hb]
  simp only [PiLp.single_apply]

omit [∀ b, CompleteSpace (E b)] in
theorem frame_expand {b : B} (hb : b ∈ e.baseSet) (v : E b) :
    v = ∑ i : Fin 4, (e.continuousLinearMapAt ℝ b v) i • BundleCoordinateGram.frame e b i := by
  rw [← BundleCoordinateGram.frame_sum, e.symmL_continuousLinearMapAt hb]

theorem cometric_mul_gram {b : B} (hb : b ∈ e.baseSet) :
    cometric e b * BundleCoordinateGram.gram e b = 1 := by
  ext i j
  have he : riesz e b i = ∑ k : Fin 4, inner ℝ (riesz e b i) (riesz e b k) • BundleCoordinateGram.frame e b k := by
    simpa only [← riesz_inner, real_inner_comm] using frame_expand e hb (riesz e b i)
  calc
    _ = inner ℝ (∑ k : Fin 4, inner ℝ (riesz e b i) (riesz e b k) • BundleCoordinateGram.frame e b k)
        (BundleCoordinateGram.frame e b j) := by
      simp only [Matrix.mul_apply, cometric, BundleCoordinateGram.gram, Matrix.gram_apply,
        sum_inner, real_inner_smul_left]
    _ = inner ℝ (riesz e b i) (BundleCoordinateGram.frame e b j) := by rw [← he]
    _ = _ := by simp only [coform_frame e hb, Matrix.one_apply]

theorem cometric_eq_inverse {b : B} (hb : b ∈ e.baseSet) :
    cometric e b = (BundleCoordinateGram.gram e b)⁻¹ := by
  have hu : IsUnit (BundleCoordinateGram.gram e b).det :=
    isUnit_iff_ne_zero.mpr (BundleCoordinateGram.gram_posDef e hb).det_pos.ne'
  calc
    _ = cometric e b * (BundleCoordinateGram.gram e b * (BundleCoordinateGram.gram e b)⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = (cometric e b * BundleCoordinateGram.gram e b) * (BundleCoordinateGram.gram e b)⁻¹ :=
      (Matrix.mul_assoc _ _ _).symm
    _ = _ := by rw [cometric_mul_gram e hb, Matrix.one_mul]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def form (b : B) (A : Fin 4 → V) : E b →L[ℝ] V :=
  ∑ i : Fin 4, (coform e b i).smulRight (A i)

omit [∀ b, CompleteSpace (E b)] in
theorem form_apply (b : B) (A : Fin 4 → V) (v : E b) :
    form e b A v = ∑ i : Fin 4, (e.continuousLinearMapAt ℝ b v) i • A i := rfl

omit [∀ b, CompleteSpace (E b)] in
theorem form_on_frame {b : B} (hb : b ∈ e.baseSet) (A : Fin 4 → V) (j : Fin 4) :
    form e b A (BundleCoordinateGram.frame e b j) = A j := by
  rw [form_apply, BundleCoordinateGram.frame, e.continuousLinearMapAt_symmL hb]
  simp only [PiLp.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem parseval_coform {b : B} (hb : b ∈ e.baseSet)
    (u : OrthonormalBasis (Fin 4) ℝ (E b)) (i j : Fin 4) :
    ∑ a : Fin 4, (e.continuousLinearMapAt ℝ b (u a)) i * (e.continuousLinearMapAt ℝ b (u a)) j =
      (BundleCoordinateGram.gram e b)⁻¹ i j := by
  rw [← cometric_eq_inverse e hb]
  change _ = inner ℝ (riesz e b i) (riesz e b j)
  rw [← u.repr.inner_map_map]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, OrthonormalBasis.repr_apply_apply,
    real_inner_comm, riesz_inner]
  exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)

theorem hilbertSchmidt_eq_inverse {b : B} (hb : b ∈ e.baseSet)
    (u : OrthonormalBasis (Fin 4) ℝ (E b)) (A : Fin 4 → V) :
    ∑ a : Fin 4, ‖form e b A (u a)‖ ^ 2 =
      ∑ i : Fin 4, ∑ j : Fin 4, (BundleCoordinateGram.gram e b)⁻¹ i j * inner ℝ (A i) (A j) := by
  simp only [← real_inner_self_eq_norm_sq, form_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, parseval_coform e hb u]
  rw [real_inner_comm (A j) (A i)]

theorem hilbertPairing_eq_inverse {b : B} (hb : b ∈ e.baseSet)
    (u : OrthonormalBasis (Fin 4) ℝ (E b)) (A C : Fin 4 → V) :
    ∑ a : Fin 4, inner ℝ (form e b A (u a)) (form e b C (u a)) =
      ∑ i : Fin 4, ∑ j : Fin 4, (BundleCoordinateGram.gram e b)⁻¹ i j * inner ℝ (A i) (C j) := by
  conv_rhs => rw [Finset.sum_comm]
  simp only [form_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, parseval_coform e hb u]
  have hm : (BundleCoordinateGram.gram e b)⁻¹ i j = (BundleCoordinateGram.gram e b)⁻¹ j i := by
    simpa only [star_trivial] using (BundleCoordinateGram.gram_posDef e hb).inv.isHermitian.apply j i
  rw [hm]

def tensor (b : B) (F : Fin 4 → Fin 4 → V) : E b →L[ℝ] E b →L[ℝ] V :=
  ∑ i : Fin 4, (coform e b i).smulRight (form e b (F i))

omit [∀ b, CompleteSpace (E b)] in
theorem tensor_apply (b : B) (F : Fin 4 → Fin 4 → V) (v w : E b) :
    tensor e b F v w = form e b (fun i => form e b (F i) w) v := by
  simp only [tensor, sum_apply, ContinuousLinearMap.smulRight_apply,
    coform, ContinuousLinearMap.comp_apply, PiLp.proj_apply, smul_apply, form_apply]

theorem tensor_hilbertSchmidt_eq_inverse {b : B} (hb : b ∈ e.baseSet)
    (u : OrthonormalBasis (Fin 4) ℝ (E b)) (F : Fin 4 → Fin 4 → V) :
    ∑ a : Fin 4, ∑ d : Fin 4, ‖tensor e b F (u a) (u d)‖ ^ 2 =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        ((BundleCoordinateGram.gram e b)⁻¹ i j * (BundleCoordinateGram.gram e b)⁻¹ k l) * inner ℝ (F i k) (F j l) := by
  simp_rw [tensor_apply]
  rw [Finset.sum_comm]
  simp_rw [hilbertSchmidt_eq_inverse e hb u]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, hilbertPairing_eq_inverse e hb u]
  simp only [Finset.mul_sum, mul_assoc]

end
end YangMillsUniqueness.Geometry.BundleCotangentMetric
