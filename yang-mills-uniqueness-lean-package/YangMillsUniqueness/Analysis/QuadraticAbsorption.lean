import Mathlib.Tactic

/-! Elementary quadratic estimates used to absorb actual comparison
errors. Every coefficient and norm will be instantiated by the concrete
spatial operators; no analytic estimate is supplied by this module. -/

namespace YangMillsUniqueness.QuadraticAbsorption

theorem young_half {α : ℝ} (hα : 0<α) (C x y : ℝ) :
    C*x*y≤(α/2)*x^2+(C^2/(2*α))*y^2 := by
  have he : (α/2)*x^2+(C^2/(2*α))*y^2-C*x*y=(α*x-C*y)^2/(2*α) := by
    field_simp
    ring
  have hz := div_nonneg (sq_nonneg (α*x-C*y)) (mul_nonneg (by norm_num : (0 : ℝ)≤2) hα.le)
  rw [←he] at hz
  linarith

theorem young {δ : ℝ} (hδ : 0<δ) (C x y : ℝ) : C*x*y≤δ*x^2+(C^2/(4*δ))*y^2 := by
  convert young_half (mul_pos (by norm_num : (0 : ℝ)<2) hδ) C x y using 1
  ring

theorem absorb_linear {X A δ : ℝ} (hX : 0≤X) (hδ : δ≤1/2) (h : X≤A+δ*X) : X≤2*A := by
  have hm := mul_le_mul_of_nonneg_right hδ hX
  linarith

theorem square_sum {X A B : ℝ} (hX : 0≤X) (hA : 0≤A) (hB : 0≤B) (h : X≤A+B) :
    X^2≤2*A^2+2*B^2 := by
  have hs := (sq_le_sq₀ hX (add_nonneg hA hB)).mpr h
  nlinarith [sq_nonneg (A-B)]

theorem threshold_pos {α K C : ℝ} (hα : 0<α) (hK : 0≤K) (hC : 0≤C) :
    0<α/(16*(1+K)*(1+C)) := by positivity

theorem threshold_bound {α K C x : ℝ} (hα : 0<α) (hK : 0≤K) (hC : 0≤C)
    (hx : x≤α/(16*(1+K)*(1+C))) : 4*K*C*x≤α/4 := by
  have hε := (threshold_pos hα hK hC).le
  have hm : K*C≤(1+K)*(1+C) := by nlinarith
  calc
    _ ≤ (4*K*C)*(α/(16*(1+K)*(1+C))) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ ≤ (4*((1+K)*(1+C)))*(α/(16*(1+K)*(1+C))) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hε
    _ = _ := by
      field_simp [ne_of_gt (show (0 : ℝ)<1+K by linarith),ne_of_gt (show (0 : ℝ)<1+C by linarith)]
      ring

end YangMillsUniqueness.QuadraticAbsorption
