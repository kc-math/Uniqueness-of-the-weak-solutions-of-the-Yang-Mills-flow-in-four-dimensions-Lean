import YangMillsUniqueness.Spatial.NewtonFundamentalSolutionRegularization

/-!
# Actual global bounds for the regularized Newton derivatives

The positive regularization removes the origin singularity. Its genuine
first and second derivatives have explicit global bounds. The gradient
square is dominated by the proved positive Laplacian source, giving a
direct route to its actual L2 integrability.
-/

namespace YangMillsUniqueness.Spatial.NewtonRegularizedBounds
noncomputable section
open Geometry Filter Set
open WeakCoulombAlignment FourDimensionalNewtonKernel
open NewtonFundamentalSolutionRegularization
open scoped BigOperators ContDiff Topology
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 2

theorem regularized_le {ε : ℝ} (hε : 0 < ε) (x : Domain) : regularized ε x ≤ (ε^2)⁻¹ := by
  apply (inv_le_inv₀ (denominator_pos hε x) (sq_pos_of_pos hε)).mpr
  exact le_add_of_nonneg_right (sq_nonneg ‖x‖)

theorem squareNorm_mul_regularized_le_one {ε : ℝ} (hε : 0 < ε) (x : Domain) :
    squareNorm x * regularized ε x ≤ 1 := by
  have hb : 0 ≤ regularized ε x := regularized_nonneg _ _
  calc
    _ ≤ denominator ε x * regularized ε x := mul_le_mul_of_nonneg_right (by
      unfold denominator
      linarith [sq_nonneg ε]) hb
    _ = 1 := mul_inv_cancel₀ (denominator_pos hε x).ne'

theorem norm_hessian_le {ε : ℝ} (hε : 0 < ε) (i j : Fin 4) (x : Domain) :
    ‖NewtonFundamentalSolutionRegularization.hessian ε i j x‖ ≤ 10*(regularized ε x)^2 := by
  have hb : 0 ≤ regularized ε x := regularized_nonneg _ _
  have hδ : ‖(if i=j then 1 else 0 : ℝ)‖ ≤ 1 := by split_ifs <;> norm_num
  have hxx : ‖x i‖*‖x j‖ ≤ squareNorm x := by
    simpa only [squareNorm,pow_two] using
      mul_le_mul (norm_coordinate_le x i) (norm_coordinate_le x j) (norm_nonneg _) (norm_nonneg _)
  have hs : squareNorm x*(regularized ε x)^3 ≤ (regularized ε x)^2 := by
    have h := mul_le_mul_of_nonneg_right (squareNorm_mul_regularized_le_one hε x) (sq_nonneg (regularized ε x))
    nlinarith
  calc
    _ ≤ ‖-2*(if i=j then 1 else 0)*(regularized ε x)^2‖ + ‖8*x i*x j*(regularized ε x)^3‖ := norm_add_le _ _
    _ = 2*‖(if i=j then 1 else 0 : ℝ)‖*(regularized ε x)^2 + 8*(‖x i‖*‖x j‖)*(regularized ε x)^3 := by
      simp only [norm_mul,norm_pow,Real.norm_of_nonneg hb,
        show ‖(-2 : ℝ)‖ = 2 by norm_num,show ‖(8 : ℝ)‖ = 8 by norm_num]
      ring
    _ ≤ 2*(regularized ε x)^2 + 8*squareNorm x*(regularized ε x)^3 := by
      gcongr
      linarith
    _ ≤ 10*(regularized ε x)^2 := by nlinarith

theorem norm_firstDerivative_le {ε : ℝ} (hε : 0 < ε) (i : Fin 4) (x : Domain) :
    ‖NewtonFundamentalSolutionRegularization.firstDerivative ε i x‖ ≤ 10*(regularized ε x)^2 := by
  have hb : 0 ≤ regularized ε x := regularized_nonneg _ _
  have hc : ‖coordinate i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    fun y => by simpa only [coordinate_apply,one_mul] using norm_coordinate_le y i
  have hxx : ‖x i‖*‖x‖ ≤ squareNorm x := by
    simpa only [squareNorm,pow_two] using mul_le_mul_of_nonneg_right (norm_coordinate_le x i) (norm_nonneg x)
  have hs : squareNorm x*(regularized ε x)^3 ≤ (regularized ε x)^2 := by
    have h := mul_le_mul_of_nonneg_right (squareNorm_mul_regularized_le_one hε x) (sq_nonneg (regularized ε x))
    nlinarith
  unfold NewtonFundamentalSolutionRegularization.firstDerivative
  apply (norm_add_le _ _).trans
  simp only [norm_smul,norm_mul,norm_pow,Real.norm_of_nonneg hb,innerSL_apply_norm,
    show ‖(-2 : ℝ)‖ = 2 by norm_num,show ‖(8 : ℝ)‖ = 8 by norm_num]
  calc
    _ ≤ 2*(regularized ε x)^2*1 + 8*squareNorm x*(regularized ε x)^3 := by
      have h2 := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*(regularized ε x)^2)
      have h3 := mul_le_mul_of_nonneg_left hxx (by positivity : 0 ≤ 8*(regularized ε x)^3)
      nlinarith
    _ ≤ 10*(regularized ε x)^2 := by nlinarith

theorem norm_firstDerivative_global_le {ε : ℝ} (hε : 0 < ε) (i : Fin 4) (x : Domain) :
    ‖NewtonFundamentalSolutionRegularization.firstDerivative ε i x‖ ≤ 10*((ε^2)⁻¹)^2 := by
  apply (norm_firstDerivative_le hε i x).trans
  gcongr
  · exact regularized_nonneg _ _
  · exact regularized_le hε x

theorem norm_first_global_le {ε : ℝ} (hε : 0 < ε) (i : Fin 4) (x : Domain) :
    ‖NewtonFundamentalSolutionRegularization.first ε i x‖ ≤ 2*(((ε^2)⁻¹)^2+(ε^2)⁻¹) := by
  have hb : 0 ≤ regularized ε x := regularized_nonneg _ _
  have hr : ‖x‖ ≤ 1+squareNorm x := by unfold squareNorm; nlinarith [sq_nonneg (‖x‖-1)]
  have hs : squareNorm x*(regularized ε x)^2 ≤ regularized ε x := by
    have h := mul_le_mul_of_nonneg_right (squareNorm_mul_regularized_le_one hε x) hb
    nlinarith
  change ‖-2*x i*(regularized ε x)^2‖ ≤ _
  simp only [norm_mul,norm_pow,Real.norm_of_nonneg hb,show ‖(-2 : ℝ)‖ = 2 by norm_num]
  calc
    _ ≤ 2*(1+squareNorm x)*(regularized ε x)^2 := by gcongr; exact (norm_coordinate_le x i).trans hr
    _ ≤ 2*((regularized ε x)^2+regularized ε x) := by nlinarith
    _ ≤ _ := by gcongr <;> exact regularized_le hε x

end
end YangMillsUniqueness.Spatial.NewtonRegularizedBounds
