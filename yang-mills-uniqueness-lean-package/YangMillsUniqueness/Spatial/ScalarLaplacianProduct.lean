import YangMillsUniqueness.Spatial.KelvinInversionLaplacian

/-!
# Actual scalar Laplacian product formula and its first-jet bound

The product identity is obtained from the literal first and second
Frechet derivatives. The pointwise bound uses only value, first operator
norms and Laplacians, without controlling either full Hessian.
-/

namespace YangMillsUniqueness.Spatial.ScalarLaplacianProduct
noncomputable section
open Geometry Set Filter
open WeakCoulombAlignment NewtonFundamentalSolutionDistribution
open scoped Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

theorem derivative_add {f g : Domain → ℝ} {x : Domain}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 4) :
    derivative (fun y => f y+g y) i x = derivative f i x+derivative g i x := by
  rw [derivative,testDerivative,fderiv_fun_add hf hg,add_apply]
  rfl

theorem laplacian_mul {f g : Domain → ℝ} {x : Domain}
    (hf : ContDiffAt ℝ (2 : ℕ∞) f x) (hg : ContDiffAt ℝ (2 : ℕ∞) g x) :
    laplacian (fun y => f y*g y) x =
      f x*laplacian g x+2*(∑ i : Fin 4, derivative f i x*derivative g i x)+laplacian f x*g x := by
  have hdf (i : Fin 4) : DifferentiableAt ℝ (derivative f i) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hdg (i : Fin 4) : DifferentiableAt ℝ (derivative g i) x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hfirst (i : Fin 4) : derivative (fun y => f y*g y) i =ᶠ[𝓝 x]
      (fun y => derivative f i y*g y+f y*derivative g i y) := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with y hy hz
    exact KelvinInversionLaplacian.derivative_mul (hy.differentiableAt (by norm_num))
      (hz.differentiableAt (by norm_num)) i
  have hsecond (i : Fin 4) : derivative (derivative (fun y => f y*g y) i) i x =
      f x*derivative (derivative g i) i x+2*(derivative f i x*derivative g i x)+
        derivative (derivative f i) i x*g x := by
    rw [derivative,testDerivative,(hfirst i).fderiv_eq]
    change derivative (fun y => derivative f i y*g y+f y*derivative g i y) i x = _
    rw [derivative_add (f := fun y => derivative f i y*g y)
      (g := fun y => f y*derivative g i y) ((hdf i).mul (hg.differentiableAt (by norm_num)))
      ((hf.differentiableAt (by norm_num)).mul (hdg i)) i]
    rw [show derivative (fun y => derivative f i y*g y) i x =
        derivative (derivative f i) i x*g x+derivative f i x*derivative g i x from
      KelvinInversionLaplacian.derivative_mul (hdf i) (hg.differentiableAt (by norm_num)) i]
    rw [show derivative (fun y => f y*derivative g i y) i x =
        derivative f i x*derivative g i x+f x*derivative (derivative g i) i x from
      KelvinInversionLaplacian.derivative_mul (hf.differentiableAt (by norm_num)) (hdg i) i]
    ring
  simp only [laplacian,Finset.mul_sum,Finset.sum_mul]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hsecond i

theorem norm_derivative_le (f : Domain → ℝ) (x : Domain) (i : Fin 4) :
    ‖derivative f i x‖ ≤ ‖fderiv ℝ f x‖ := by
  have h := (fderiv ℝ f x).le_opNorm (EuclideanSpace.single i 1)
  simpa only [derivative, testDerivative, PiLp.norm_single,norm_one,mul_one] using h

theorem norm_cross_le (f g : Domain → ℝ) (x : Domain) :
    ‖∑ i : Fin 4, derivative f i x*derivative g i x‖ ≤ 4*‖fderiv ℝ f x‖*‖fderiv ℝ g x‖ := by
  calc
    _ ≤ ∑ i : Fin 4, ‖derivative f i x*derivative g i x‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, ‖fderiv ℝ f x‖*‖fderiv ℝ g x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (norm_derivative_le f x i) (norm_derivative_le g x i)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem norm_laplacian_mul_le {f g : Domain → ℝ} {x : Domain}
    (hf : ContDiffAt ℝ (2 : ℕ∞) f x) (hg : ContDiffAt ℝ (2 : ℕ∞) g x) :
    ‖laplacian (fun y => f y*g y) x‖ ≤
      ‖f x‖*‖laplacian g x‖+8*‖fderiv ℝ f x‖*‖fderiv ℝ g x‖+‖laplacian f x‖*‖g x‖ := by
  rw [laplacian_mul hf hg]
  calc
    _ ≤ ‖f x*laplacian g x+2*(∑ i : Fin 4, derivative f i x*derivative g i x)‖+
        ‖laplacian f x*g x‖ := norm_add_le _ _
    _ ≤ (‖f x*laplacian g x‖+‖2*(∑ i : Fin 4, derivative f i x*derivative g i x)‖)+
        ‖laplacian f x*g x‖ := add_le_add_left (norm_add_le _ _) _
    _ = ‖f x‖*‖laplacian g x‖+2*‖∑ i : Fin 4, derivative f i x*derivative g i x‖+
        ‖laplacian f x‖*‖g x‖ := by simp only [norm_mul,show ‖(2 : ℝ)‖=2 by norm_num]
    _ ≤ _ := by nlinarith [norm_cross_le f g x]

end
end YangMillsUniqueness.Spatial.ScalarLaplacianProduct
