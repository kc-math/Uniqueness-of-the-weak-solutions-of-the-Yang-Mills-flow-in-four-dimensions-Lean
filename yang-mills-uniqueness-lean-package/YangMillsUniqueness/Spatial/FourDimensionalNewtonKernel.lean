import YangMillsUniqueness.Spatial.WeakCoulombAlignment
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Actual off-origin calculus for the four-dimensional Newton kernel

The unnormalised potential is `||x||^-2`. Its genuine Frechet first and
second derivatives are computed, including the harmonic trace and the
degree-minus-four Hessian size bound. This is off-origin kernel calculus;
it does not assert a distributional fundamental-solution identity, a
Neumann Green representation, or singular-integral boundedness.
-/

namespace YangMillsUniqueness.Spatial.FourDimensionalNewtonKernel
noncomputable section
open Geometry Filter Set
open WeakCoulombAlignment
open scoped BigOperators ContDiff Topology
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 2

def squareNorm (x : Domain) : ℝ := ‖x‖^2
def potential (x : Domain) : ℝ := (squareNorm x)⁻¹
def coordinate (i : Fin 4) : Domain →L[ℝ] ℝ :=
  PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i

@[simp] theorem coordinate_apply (i : Fin 4) (x : Domain) : coordinate i x = x i := rfl

theorem squareNorm_pos {x : Domain} (hx : x ≠ 0) : 0 < squareNorm x :=
  sq_pos_of_pos (norm_pos_iff.mpr hx)

theorem squareNorm_sum (x : Domain) : (∑ i : Fin 4, (x i)^2) = squareNorm x := by
  simpa only [squareNorm,Real.norm_eq_abs,sq_abs] using
    (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => ℝ) x).symm

theorem norm_coordinate_le (x : Domain) (i : Fin 4) : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i

theorem contDiffAt_potential {x : Domain} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) potential x := by
  exact (contDiff_norm_sq ℝ).contDiffAt.inv (squareNorm_pos hx).ne'

theorem hasFDerivAt_potential {x : Domain} (hx : x ≠ 0) :
    HasFDerivAt potential ((-2*(potential x)^2) • innerSL ℝ x) x := by
  have h := (hasDerivAt_inv (squareNorm_pos hx).ne').comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  convert h using 1
  · funext y
    rfl
  · ext y
    simp only [smul_apply, smul_eq_mul, potential,squareNorm]
    field_simp
    ring

def first (i : Fin 4) (x : Domain) : ℝ := -2*x i*(potential x)^2

theorem first_eq_testDerivative (i : Fin 4) {x : Domain} (hx : x ≠ 0) :
    testDerivative potential x i = first i x := by
  rw [testDerivative,(hasFDerivAt_potential hx).fderiv]
  simp only [smul_apply,innerSL_apply_apply,
    EuclideanSpace.inner_single_right,one_mul,smul_eq_mul,first,starRingEnd_apply,star_trivial]
  ring

def hessian (i j : Fin 4) (x : Domain) : ℝ :=
  -2*(if i=j then 1 else 0)*(potential x)^2 + 8*x i*x j*(potential x)^3

def firstDerivative (i : Fin 4) (x : Domain) : Domain →L[ℝ] ℝ :=
  (-2*(potential x)^2) • coordinate i + (8*x i*(potential x)^3) • innerSL ℝ x

theorem hasFDerivAt_first (i : Fin 4) {x : Domain} (hx : x ≠ 0) :
    HasFDerivAt (first i) (firstDerivative i x) x := by
  have hp := hasFDerivAt_potential hx
  have h := ((coordinate i).hasFDerivAt.mul (hp.pow 2)).const_mul (-2)
  convert h using 1
  · funext y
    change -2*y i*(potential y)^2 = -2*(y i*(potential y)^2)
    ring
  · ext y
    simp only [firstDerivative,add_apply, smul_apply,
      coordinate_apply,smul_eq_mul]
    ring

theorem testDerivative_first (i j : Fin 4) {x : Domain} (hx : x ≠ 0) :
    testDerivative (first i) x j = hessian i j x := by
  rw [testDerivative,(hasFDerivAt_first i hx).fderiv]
  simp only [firstDerivative,add_apply, smul_apply,
    coordinate_apply,PiLp.single_apply,innerSL_apply_apply,
    EuclideanSpace.inner_single_right,one_mul,smul_eq_mul,hessian,starRingEnd_apply,star_trivial]
  split_ifs <;> ring

theorem hessian_eq_second_testDerivative (i j : Fin 4) {x : Domain} (hx : x ≠ 0) :
    testDerivative (fun y => testDerivative potential y i) x j = hessian i j x := by
  have he : (fun y => testDerivative potential y i) =ᶠ[𝓝 x] first i := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact first_eq_testDerivative i hy
  rw [testDerivative,he.fderiv_eq]
  exact testDerivative_first i j hx

theorem hessian_symm (i j : Fin 4) (x : Domain) : hessian i j x = hessian j i x := by
  by_cases hij : i=j
  · subst j; rfl
  · have hji : j≠i := Ne.symm hij
    simp only [hessian,ite_eq_right hij,ite_eq_right hji]
    ring

theorem trace_hessian_zero (x : Domain) :
    (∑ i : Fin 4, hessian i i x) = 0 := by
  have hs := squareNorm_sum x
  have hi : squareNorm x*(potential x)^3 = (potential x)^2 := by
    unfold potential
    field_simp
  calc
    _ = -8*(potential x)^2 + 8*(∑ i : Fin 4, (x i)^2)*(potential x)^3 := by
      simp only [hessian,ite_true,Fin.sum_univ_four]
      ring
    _ = 0 := by rw [hs]; nlinarith [hi]

theorem harmonic_away_zero {x : Domain} (hx : x ≠ 0) :
    (∑ i : Fin 4, testDerivative (fun y => testDerivative potential y i) x i) = 0 := by
  simp_rw [hessian_eq_second_testDerivative _ _ hx]
  exact trace_hessian_zero x

theorem norm_hessian_le (i j : Fin 4) {x : Domain} (hx : x ≠ 0) :
    ‖hessian i j x‖ ≤ 10*(potential x)^2 := by
  have hp : 0 ≤ potential x := inv_nonneg.mpr (squareNorm_pos hx).le
  have hδ : ‖(if i=j then 1 else 0 : ℝ)‖ ≤ 1 := by split_ifs <;> norm_num
  have hxx : ‖x i‖*‖x j‖ ≤ squareNorm x := by
    simpa only [squareNorm,pow_two] using
      mul_le_mul (norm_coordinate_le x i) (norm_coordinate_le x j) (norm_nonneg _) (norm_nonneg _)
  have hi : squareNorm x*(potential x)^3 = (potential x)^2 := by
    unfold potential
    field_simp
  calc
    _ ≤ ‖-2*(if i=j then 1 else 0)*(potential x)^2‖ + ‖8*x i*x j*(potential x)^3‖ := norm_add_le _ _
    _ = 2*‖(if i=j then 1 else 0 : ℝ)‖*(potential x)^2 + 8*(‖x i‖*‖x j‖)*(potential x)^3 := by
      simp only [norm_mul,norm_pow,Real.norm_of_nonneg hp,
        show ‖(-2 : ℝ)‖ = 2 by norm_num,show ‖(8 : ℝ)‖ = 8 by norm_num]
      ring
    _ ≤ 2*(potential x)^2 + 8*squareNorm x*(potential x)^3 := by
      apply add_le_add
      · simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hδ (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg (potential x))
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxx (by norm_num)) (pow_nonneg hp 3)
    _ = 10*(potential x)^2 := by nlinarith [hi]

theorem norm_hessian_le_inverse_four (i j : Fin 4) {x : Domain} (hx : x ≠ 0) :
    ‖hessian i j x‖ ≤ 10/(‖x‖^4) := by
  convert norm_hessian_le i j hx using 1
  simp only [potential,squareNorm,div_eq_mul_inv,← inv_pow,← pow_mul]

end
end YangMillsUniqueness.Spatial.FourDimensionalNewtonKernel
