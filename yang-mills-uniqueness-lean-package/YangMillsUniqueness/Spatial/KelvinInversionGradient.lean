import YangMillsUniqueness.Spatial.KelvinInversionLaplacian

/-!
# Actual Kelvin gradient and annular Laplacian bounds
-/

namespace YangMillsUniqueness.Spatial.KelvinInversionGradient
noncomputable section
open Geometry Set Filter
open WeakCoulombAlignment FourDimensionalNewtonKernel KelvinInversionCalculus KelvinInversionCoordinates
open NewtonFundamentalSolutionDistribution (derivative laplacian)
open scoped Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

theorem norm_fderiv_inversion {x : Domain} (hx : x ≠ 0) :
    ‖fderiv ℝ inversion x‖ = potential x := by
  rw [inversion_eq,(EuclideanGeometry.hasFDerivAt_inversion (c := (0 : Domain)) (R := 1) hx).fderiv]
  rw [norm_smul]
  have hR : ‖((ℝ ∙ (x-(0 : Domain)))ᗮ.reflection : Domain →L[ℝ] Domain)‖ = 1 :=
    ((ℝ ∙ (x-(0 : Domain)))ᗮ.reflection.toLinearIsometry).norm_toContinuousLinearMap
  rw [hR,mul_one]
  simp only [potential,squareNorm,dist_zero_right,
    one_div,inv_pow]
  exact Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))

theorem norm_fderiv_comp_le {u : Domain → ℝ} {x : Domain} (hx : x ≠ 0)
    (hu : DifferentiableAt ℝ u (inversion x)) :
    ‖fderiv ℝ (u ∘ inversion) x‖ ≤ potential x*‖fderiv ℝ u (inversion x)‖ := by
  rw [fderiv_comp x hu (hasFDerivAt_inversion hx).differentiableAt]
  exact ((fderiv ℝ u (inversion x)).opNorm_comp_le (fderiv ℝ inversion x)).trans_eq
    (by rw [norm_fderiv_inversion hx,mul_comm])

theorem potential_le_one {x : Domain} (hx : 1 ≤ ‖x‖) : potential x ≤ 1 := by
  exact inv_le_one_of_one_le₀ (by unfold squareNorm; nlinarith : 1 ≤ squareNorm x)

theorem norm_fderiv_comp_le_outer {u : Domain → ℝ} {x : Domain} (hx : 1 ≤ ‖x‖)
    (hu : DifferentiableAt ℝ u (inversion x)) :
    ‖fderiv ℝ (u ∘ inversion) x‖ ≤ ‖fderiv ℝ u (inversion x)‖ := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hx)
  exact (norm_fderiv_comp_le hx0 hu).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (potential_le_one hx) (norm_nonneg _))

theorem radial_derivative (u : Domain → ℝ) (x y : Domain) :
    (∑ k : Fin 4, x k*derivative u k y) = fderiv ℝ u y x :=
  (continuousLinearMap_apply (fderiv ℝ u y) x).symm

theorem norm_laplacian_comp_le_outer {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    {x : Domain} (hx1 : 1 ≤ ‖x‖) (hx2 : ‖x‖ ≤ 2) :
    ‖laplacian (u ∘ inversion) x‖ ≤
      ‖laplacian u (inversion x)‖ + 8*‖fderiv ℝ u (inversion x)‖ := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hx1)
  have hp0 : 0 ≤ potential x := inv_nonneg.mpr (sq_nonneg ‖x‖)
  have hp1 := potential_le_one hx1
  have hp2 : (potential x)^2 ≤ 1 := by nlinarith
  rw [KelvinInversionLaplacian.laplacian_comp_potential hu hx0,radial_derivative]
  calc
    _ ≤ ‖(potential x)^2*laplacian u (inversion x)‖ +
        ‖4*(potential x)^2*fderiv ℝ u (inversion x) x‖ := norm_sub_le _ _
    _ = (potential x)^2*‖laplacian u (inversion x)‖ +
        4*(potential x)^2*‖fderiv ℝ u (inversion x) x‖ := by
      simp only [norm_mul,Real.norm_of_nonneg (sq_nonneg _),show ‖(4 : ℝ)‖=4 by norm_num]
    _ ≤ ‖laplacian u (inversion x)‖ + 4*(‖fderiv ℝ u (inversion x)‖*‖x‖) := by
      gcongr
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hp2 (norm_nonneg (laplacian u (inversion x)))
      · linarith
      · exact (fderiv ℝ u (inversion x)).le_opNorm x
    _ ≤ _ := by nlinarith [norm_nonneg (fderiv ℝ u (inversion x))]

end
end YangMillsUniqueness.Spatial.KelvinInversionGradient
