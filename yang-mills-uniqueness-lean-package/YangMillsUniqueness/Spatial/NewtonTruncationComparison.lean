import YangMillsUniqueness.Spatial.NewtonRegularizedBounds
import YangMillsUniqueness.Spatial.NewtonFundamentalSolutionMass

/-!
# Uniform L1 comparison of hard and smooth Newton Hessian truncations

The difference between the genuine Hessian cut off at radius epsilon and
the Hessian of the regularized potential is dominated by sixteen times
the actual positive regularized Laplacian source. Its constructed total
mass gives an epsilon-independent L1 bound. No singular-integral L2
estimate or Neumann representation is assumed or concluded.
-/

namespace YangMillsUniqueness.Spatial.NewtonTruncationComparison
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment FourDimensionalNewtonKernel
open scoped Topology
set_option maxHeartbeats 2000000
set_option maxSynthPendingDepth 2

private theorem outside_bound {s e a b ξ δ : ℝ} (he : 0 ≤ e)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : s*a=1) (hb : (e+s)*b=1)
    (hes : e ≤ s) (hξ : ‖ξ‖ ≤ s) (hδ : ‖δ‖ ≤ 1) :
    ‖(-2*δ*a^2+8*ξ*a^3)-(-2*δ*b^2+8*ξ*b^3)‖ ≤ 16*(8*e*b^3) := by
  have hab : a-b = e*a*b := by
    calc
      _ = a*((e+s)*b)-b*(s*a) := by rw [hb,ha]; ring
      _ = _ := by ring
  have hba : b ≤ a := by rw [← sub_nonneg,hab]; positivity
  have ha2 : a ≤ 2*b := by
    have h1 : 1 ≤ 2*s*b := by nlinarith [mul_le_mul_of_nonneg_right hes hb0]
    calc
      a = a*1 := (mul_one _).symm
      _ ≤ a*(2*s*b) := mul_le_mul_of_nonneg_left h1 ha0
      _ = 2*b*(s*a) := by ring
      _ = 2*b := by rw [ha,mul_one]
  have hs2 : 0 ≤ a^2-b^2 := sub_nonneg.mpr (by gcongr)
  have hs3 : 0 ≤ a^3-b^3 := sub_nonneg.mpr (by gcongr)
  have hf : 2*(a^2-b^2) ≤ 12*e*b^3 := by
    rw [show a^2-b^2=(a-b)*(a+b) by ring,hab]
    calc
      _ = (2*(e*a*b))*(a+b) := by ring
      _ ≤ (2*(e*(2*b)*b))*(2*b+b) := by gcongr
      _ = _ := by ring
  have hg : 8*s*(a^3-b^3) ≤ 56*e*b^3 := by
    rw [show a^3-b^3=(a-b)*(a^2+a*b+b^2) by ring,hab]
    calc
      _ = 8*e*b*(s*a)*(a^2+a*b+b^2) := by ring
      _ = 8*e*b*(a^2+a*b+b^2) := by rw [ha,mul_one]
      _ ≤ 8*e*b*((2*b)^2+(2*b)*b+b^2) := by gcongr
      _ = _ := by ring
  calc
    _ = ‖(-2*δ)*(a^2-b^2)+(8*ξ)*(a^3-b^3)‖ := by congr 1; ring
    _ ≤ ‖(-2*δ)*(a^2-b^2)‖+‖(8*ξ)*(a^3-b^3)‖ := norm_add_le _ _
    _ = 2*‖δ‖*(a^2-b^2)+8*‖ξ‖*(a^3-b^3) := by
      simp only [norm_mul,Real.norm_of_nonneg hs2,Real.norm_of_nonneg hs3,
        show ‖(-2 : ℝ)‖=2 by norm_num,show ‖(8 : ℝ)‖=8 by norm_num]
    _ ≤ 2*(a^2-b^2)+8*s*(a^3-b^3) := by gcongr; linarith
    _ ≤ 16*(8*e*b^3) := by nlinarith [mul_nonneg he (pow_nonneg hb0 3)]

def hardTruncation (ε : ℝ) (i j : Fin 4) (x : Domain) : ℝ :=
  if ε < ‖x‖ then hessian i j x else 0

def difference (ε : ℝ) (i j : Fin 4) (x : Domain) : ℝ :=
  hardTruncation ε i j x-NewtonFundamentalSolutionRegularization.hessian ε i j x

theorem norm_difference_le_source {ε : ℝ} (hε : 0 < ε) (i j : Fin 4) (x : Domain) :
    ‖difference ε i j x‖ ≤ 16*NewtonFundamentalSolutionRegularization.source ε x := by
  let s := squareNorm x
  let e := ε^2
  let a := potential x
  let b := NewtonFundamentalSolutionRegularization.regularized ε x
  have hb0 : 0 ≤ b := NewtonFundamentalSolutionRegularization.regularized_nonneg _ _
  have he : 0 ≤ e := sq_nonneg ε
  have hb : (e+s)*b=1 := mul_inv_cancel₀ (NewtonFundamentalSolutionRegularization.denominator_pos hε x).ne'
  by_cases hx : ε < ‖x‖
  · have hn : 0 < ‖x‖ := hε.trans hx
    have hs : 0 < s := sq_pos_of_pos hn
    have ha0 : 0 ≤ a := inv_nonneg.mpr hs.le
    have ha : s*a=1 := mul_inv_cancel₀ hs.ne'
    have hes : e ≤ s := by dsimp [e,s,squareNorm]; nlinarith
    have hxx : ‖x i*x j‖ ≤ s := by
      rw [norm_mul]
      exact (mul_le_mul (norm_coordinate_le x i) (norm_coordinate_le x j) (norm_nonneg _) (norm_nonneg _)).trans_eq
        (by dsimp [s,squareNorm]; ring)
    have hδ : ‖(if i=j then 1 else 0 : ℝ)‖ ≤ 1 := by split_ifs <;> norm_num
    have hd : difference ε i j x =
        (-2*(if i=j then 1 else 0)*a^2+8*(x i*x j)*a^3)-
          (-2*(if i=j then 1 else 0)*b^2+8*(x i*x j)*b^3) := by
      unfold difference hardTruncation
      rw [ite_eq_left hx]
      unfold FourDimensionalNewtonKernel.hessian NewtonFundamentalSolutionRegularization.hessian
      change _ = (-2*(if i=j then 1 else 0)*potential x^2+8*(x i*x j)*potential x^3)-
        (-2*(if i=j then 1 else 0)*(NewtonFundamentalSolutionRegularization.regularized ε x)^2+
          8*(x i*x j)*(NewtonFundamentalSolutionRegularization.regularized ε x)^3)
      ring
    rw [hd]
    exact outside_bound he ha0 hb0 ha hb hes hxx hδ
  · have hs : s ≤ e := by dsimp [s,e,squareNorm]; nlinarith [norm_nonneg x]
    have hpow : b^2 = (e+s)*b^3 := by
      calc
        _ = ((e+s)*b)*b^2 := by rw [hb,one_mul]
        _ = _ := by ring
    have h2 : b^2 ≤ 2*e*b^3 := by rw [hpow]; exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hb0 3)
    have hnorm := NewtonRegularizedBounds.norm_hessian_le hε i j x
    unfold difference hardTruncation
    rw [ite_eq_right hx,zero_sub,norm_neg]
    change _ ≤ 16*(8*e*b^3)
    change _ ≤ 10*b^2 at hnorm
    nlinarith [mul_nonneg he (pow_nonneg hb0 3)]

theorem difference_measurable (ε : ℝ) (i j : Fin 4) : Measurable (difference ε i j) := by
  have h0 : Measurable (hessian i j) := by
    unfold hessian potential squareNorm
    fun_prop
  have h1 : Measurable (NewtonFundamentalSolutionRegularization.hessian ε i j) := by
    unfold NewtonFundamentalSolutionRegularization.hessian
      NewtonFundamentalSolutionRegularization.regularized NewtonFundamentalSolutionRegularization.denominator squareNorm
    fun_prop
  exact (h0.ite (measurableSet_lt measurable_const continuous_norm.measurable) measurable_const).sub h1

theorem difference_integrable {ε : ℝ} (hε : 0 < ε) (i j : Fin 4) :
    Integrable (difference ε i j) (volume : Measure Domain) := by
  exact ((NewtonFundamentalSolutionMass.source_integrable hε).const_mul 16).mono'
    (difference_measurable ε i j).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_difference_le_source hε i j))

theorem integral_norm_difference_le {ε : ℝ} (hε : 0 < ε) (i j : Fin 4) :
    (∫ x, ‖difference ε i j x‖) ≤ 64*Real.pi^2 := by
  calc
    _ ≤ ∫ x, 16*NewtonFundamentalSolutionRegularization.source ε x :=
      integral_mono (difference_integrable hε i j).norm
        ((NewtonFundamentalSolutionMass.source_integrable hε).const_mul 16) (norm_difference_le_source hε i j)
    _ = _ := by rw [integral_const_mul,NewtonFundamentalSolutionMass.integral_source hε]; ring

end
end YangMillsUniqueness.Spatial.NewtonTruncationComparison
