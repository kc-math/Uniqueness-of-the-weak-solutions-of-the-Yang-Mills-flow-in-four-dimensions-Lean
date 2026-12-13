import YangMillsUniqueness.Spatial.FourDimensionalNewtonKernel

/-!
# Genuine differential and two-sided size control of the Newton Hessian

The derivative of each actual Hessian coefficient has degree-minus-five
size. The mean-value theorem consequently proves the off-diagonal
Lipschitz estimates for its actual translation kernel. These are kernel
calculus facts; no singular-integral or Neumann representation is assumed.
-/

namespace YangMillsUniqueness.Spatial.FourDimensionalNewtonKernelRegularity
noncomputable section
open Geometry Filter Set Metric
open WeakCoulombAlignment FourDimensionalNewtonKernel
open scoped ContDiff Topology
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 2

def hessianDerivative (i j : Fin 4) (x : Domain) : Domain →L[ℝ] ℝ :=
  (8*(if i=j then 1 else 0)*(potential x)^3) • innerSL ℝ x +
    (8*x j*(potential x)^3) • coordinate i +
    (8*x i*(potential x)^3) • coordinate j -
    (48*x i*x j*(potential x)^4) • innerSL ℝ x

theorem hasFDerivAt_hessian (i j : Fin 4) {x : Domain} (hx : x ≠ 0) :
    HasFDerivAt (hessian i j) (hessianDerivative i j x) x := by
  have hp := hasFDerivAt_potential hx
  have ha := (hp.pow 2).const_mul (-2*(if i=j then 1 else 0 : ℝ))
  have hb := (((coordinate i).hasFDerivAt.mul (coordinate j).hasFDerivAt).mul (hp.pow 3)).const_mul 8
  convert ha.add hb using 1
  · funext y
    change -2*(if i=j then 1 else 0)*(potential y)^2 + 8*y i*y j*(potential y)^3 =
      (-2*(if i=j then 1 else 0))*(potential y)^2 + 8*((y i*y j)*(potential y)^3)
    ring
  · ext y
    simp only [hessianDerivative, add_apply, sub_apply,
      smul_apply,coordinate_apply,smul_eq_mul,Pi.mul_apply]
    ring

theorem norm_coordinate_le_one (i : Fin 4) : ‖coordinate i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => by
    simpa only [coordinate_apply,one_mul] using norm_coordinate_le x i

theorem norm_hessianDerivative_le (i j : Fin 4) {x : Domain} (hx : x ≠ 0) :
    ‖hessianDerivative i j x‖ ≤ 72*‖x‖*(potential x)^3 := by
  have hp : 0 ≤ potential x := inv_nonneg.mpr (squareNorm_pos hx).le
  have hδ : ‖(if i=j then 1 else 0 : ℝ)‖ ≤ 1 := by split_ifs <;> norm_num
  have hxx : ‖x i‖*‖x j‖ ≤ squareNorm x := by
    simpa only [squareNorm,pow_two] using
      mul_le_mul (norm_coordinate_le x i) (norm_coordinate_le x j) (norm_nonneg _) (norm_nonneg _)
  have hi : squareNorm x*(potential x)^4 = (potential x)^3 := by
    unfold potential
    field_simp
  have ha : ‖(8*(if i=j then 1 else 0 : ℝ)*(potential x)^3) • innerSL ℝ x‖ ≤ 8*‖x‖*(potential x)^3 := by
    rw [norm_smul,innerSL_apply_norm]
    simp only [norm_mul,norm_pow,Real.norm_of_nonneg hp,show ‖(8 : ℝ)‖ = 8 by norm_num]
    calc
      _ ≤ 8*1*(potential x)^3*‖x‖ := by gcongr
      _ = _ := by ring
  have hb : ‖(8*x j*(potential x)^3) • coordinate i‖ ≤ 8*‖x‖*(potential x)^3 := by
    rw [norm_smul]
    simp only [norm_mul,norm_pow,Real.norm_of_nonneg hp,show ‖(8 : ℝ)‖ = 8 by norm_num]
    calc
      _ ≤ 8*‖x‖*(potential x)^3*1 := by
        gcongr
        · exact norm_coordinate_le x j
        · exact norm_coordinate_le_one i
      _ = _ := by ring
  have hc : ‖(8*x i*(potential x)^3) • coordinate j‖ ≤ 8*‖x‖*(potential x)^3 := by
    rw [norm_smul]
    simp only [norm_mul,norm_pow,Real.norm_of_nonneg hp,show ‖(8 : ℝ)‖ = 8 by norm_num]
    calc
      _ ≤ 8*‖x‖*(potential x)^3*1 := by
        gcongr
        · exact norm_coordinate_le x i
        · exact norm_coordinate_le_one j
      _ = _ := by ring
  have hd : ‖(48*x i*x j*(potential x)^4) • innerSL ℝ x‖ ≤ 48*‖x‖*(potential x)^3 := by
    rw [norm_smul,innerSL_apply_norm]
    simp only [norm_mul,norm_pow,Real.norm_of_nonneg hp,show ‖(48 : ℝ)‖ = 48 by norm_num]
    calc
      _ = 48*(‖x i‖*‖x j‖)*(potential x)^4*‖x‖ := by ring
      _ ≤ 48*squareNorm x*(potential x)^4*‖x‖ := by gcongr
      _ = 48*‖x‖*(squareNorm x*(potential x)^4) := by ring
      _ = 48*‖x‖*(potential x)^3 := by rw [hi]
  calc
    _ ≤ ‖(8*(if i=j then 1 else 0 : ℝ)*(potential x)^3) • innerSL ℝ x +
          (8*x j*(potential x)^3) • coordinate i + (8*x i*(potential x)^3) • coordinate j‖ +
        ‖(48*x i*x j*(potential x)^4) • innerSL ℝ x‖ := norm_sub_le _ _
    _ ≤ ((‖(8*(if i=j then 1 else 0 : ℝ)*(potential x)^3) • innerSL ℝ x‖+
          ‖(8*x j*(potential x)^3) • coordinate i‖)+
          ‖(8*x i*(potential x)^3) • coordinate j‖)+
        ‖(48*x i*x j*(potential x)^4) • innerSL ℝ x‖ :=
      add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _
    _ ≤ ((8*‖x‖*(potential x)^3+8*‖x‖*(potential x)^3)+8*‖x‖*(potential x)^3)+48*‖x‖*(potential x)^3 :=
      add_le_add (add_le_add (add_le_add ha hb) hc) hd
    _ = _ := by ring

theorem norm_fderiv_hessian_le (i j : Fin 4) {x : Domain} (hx : x ≠ 0) :
    ‖fderiv ℝ (hessian i j) x‖ ≤ 72/(‖x‖^5) := by
  rw [(hasFDerivAt_hessian i j hx).fderiv]
  convert norm_hessianDerivative_le i j hx using 1
  unfold potential squareNorm
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp

theorem hessian_difference_le (i j : Fin 4) {x y : Domain} (hx : x ≠ 0)
    (hxy : ‖y-x‖ ≤ ‖x‖/2) :
    ‖hessian i j y-hessian i j x‖ ≤ (2304/(‖x‖^5))*‖y-x‖ := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hzlower {z : Domain} (hz : z ∈ closedBall x (‖x‖/2)) : ‖x‖/2 ≤ ‖z‖ := by
    have hz' : ‖z-x‖ ≤ ‖x‖/2 := by simpa only [mem_closedBall,dist_eq_norm] using hz
    have hntri' : ‖x‖ ≤ ‖z-x‖+‖z‖ := by
      calc
        ‖x‖ = ‖z-(z-x)‖ := by congr 1; abel
        _ ≤ ‖z‖+‖z-x‖ := norm_sub_le _ _
        _ = _ := by ring
    linarith
  apply Convex.norm_image_sub_le_of_norm_fderiv_le
    (s := closedBall x (‖x‖/2)) (fun z hz => (hasFDerivAt_hessian i j (by
      have hp := hzlower hz
      exact norm_pos_iff.mp (by linarith))).differentiableAt)
    (fun z hz => ?_) (convex_closedBall x (‖x‖/2))
    (mem_closedBall_self (by positivity)) (by simpa only [mem_closedBall,dist_eq_norm] using hxy)
  have hp : 0 < ‖z‖ := by have hh := hzlower hz; linarith
  apply (norm_fderiv_hessian_le i j (norm_pos_iff.mp hp)).trans
  calc
    _ ≤ 72/((‖x‖/2)^5) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) (hzlower hz) 5)
    _ = 2304/(‖x‖^5) := by ring

theorem potential_smul (t : ℝ) (x : Domain) :
    potential (t • x) = (t^2)⁻¹*potential x := by
  simp only [potential,squareNorm,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_inv_rev]
  ring

theorem hessian_smul (i j : Fin 4) {t : ℝ} (ht : t ≠ 0) (x : Domain) :
    hessian i j (t • x) = (t^4)⁻¹*hessian i j x := by
  simp only [hessian,PiLp.smul_apply,smul_eq_mul,potential_smul]
  field_simp

theorem hessian_neg (i j : Fin 4) (x : Domain) : hessian i j (-x) = hessian i j x := by
  simpa only [neg_one_smul,show (-1 : ℝ)^4 = 1 by norm_num,inv_one,one_mul] using
    hessian_smul i j (t := (-1 : ℝ)) (by norm_num) x

/-- The actual translation kernel, prior to normalisation or boundary correction. -/
def kernel (i j : Fin 4) (x y : Domain) : ℝ := hessian i j (x-y)

theorem kernel_symm (i j : Fin 4) (x y : Domain) : kernel i j x y = kernel i j y x := by
  unfold kernel
  rw [show y-x = -(x-y) by abel,hessian_neg]

theorem norm_kernel_le (i j : Fin 4) {x y : Domain} (hxy : x ≠ y) :
    ‖kernel i j x y‖ ≤ 10/(dist x y)^4 := by
  exact norm_hessian_le_inverse_four i j (sub_ne_zero.mpr hxy)

theorem kernel_difference_left_le (i j : Fin 4) {x x' y : Domain} (hxy : x ≠ y)
    (hx' : dist x' x ≤ dist x y/2) :
    ‖kernel i j x' y-kernel i j x y‖ ≤ (2304/(dist x y)^5)*dist x' x := by
  have hnorm : ‖(x'-y)-(x-y)‖ = dist x' x := by
    rw [show (x'-y)-(x-y) = x'-x by abel]
    rfl
  have hb := hessian_difference_le i j (sub_ne_zero.mpr hxy)
    (y := x'-y) (by simpa only [hnorm,← dist_eq_norm] using hx')
  rw [hnorm,← dist_eq_norm] at hb
  exact hb

theorem kernel_difference_right_le (i j : Fin 4) {x y y' : Domain} (hxy : x ≠ y)
    (hy' : dist y' y ≤ dist x y/2) :
    ‖kernel i j x y'-kernel i j x y‖ ≤ (2304/(dist x y)^5)*dist y' y := by
  have hnorm : ‖(x-y')-(x-y)‖ = dist y' y := by
    rw [show (x-y')-(x-y) = -(y'-y) by abel,norm_neg]
    rfl
  have hb := hessian_difference_le i j (sub_ne_zero.mpr hxy)
    (y := x-y') (by simpa only [hnorm,← dist_eq_norm] using hy')
  rw [hnorm,← dist_eq_norm] at hb
  exact hb

end
end YangMillsUniqueness.Spatial.FourDimensionalNewtonKernelRegularity
