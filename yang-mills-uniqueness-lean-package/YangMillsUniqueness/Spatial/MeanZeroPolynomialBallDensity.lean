import YangMillsUniqueness.Spatial.PolynomialBallDensity
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Sequences

/-!
# Mean-zero scalar polynomial approximations in actual ball L2

The actual integral and constant inclusion are bounded linear maps on
finite-volume L2. Their mean-subtraction map is continuous. Applying it
to the proved polynomial approximations retains genuine polynomial
representatives and gives an exactly mean-zero approximating sequence.
-/

namespace YangMillsUniqueness.Spatial.MeanZeroPolynomialBallDensity
noncomputable section
open MeasureTheory Geometry Set Metric Filter MvPolynomial
open WeakCoulombAlignment PolynomialNeumannAlgebra PolynomialNeumannCalculus PolynomialBallDensity
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

theorem exists_polynomial_sequence (r : ℝ) (f : ScalarL2 r) :
    ∃ p : ℕ → Poly (Fin 4), Tendsto (fun n => polynomialL2 r (p n)) atTop (𝓝 f) := by
  obtain ⟨u,hu,hlim⟩ := mem_closure_iff_seq_limit.mp ((polynomialL2_denseRange r) f)
  choose p hp using hu
  exact ⟨p,hlim.congr' (Eventually.of_forall fun n => (hp n).symm)⟩

def integralL (r : ℝ) : ScalarL2 r →L[ℝ] ℝ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing (domainMeasure (ball (0 : Domain) r)) 2 2
    (Lp.const 2 (domainMeasure (ball (0 : Domain) r)) (1 : ℝ))

theorem integralL_apply (r : ℝ) (f : ScalarL2 r) : integralL r f = ∫ x, f x ∂domainMeasure (ball (0 : Domain) r) := by
  rw [integralL, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := domainMeasure (ball (0 : Domain) r)) (c := (1 : ℝ))] with x hx
  simp only [ContinuousLinearMap.lsmul_apply, hx, Function.const_apply, one_smul]

def constantL (r : ℝ) : ℝ →L[ℝ] ScalarL2 r :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (Lp.const 2 (domainMeasure (ball (0 : Domain) r)) (1 : ℝ))

theorem constantL_ae (r c : ℝ) : constantL r c =ᵐ[domainMeasure (ball (0 : Domain) r)] fun _ => c := by
  filter_upwards [Lp.coeFn_smul c (Lp.const 2 (domainMeasure (ball (0 : Domain) r)) (1 : ℝ)),
    Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := domainMeasure (ball (0 : Domain) r)) (c := (1 : ℝ))] with x hx hy
  change (c • Lp.const 2 (domainMeasure (ball (0 : Domain) r)) (1 : ℝ)) x = c
  rw [hx]
  change c * (Lp.const 2 (domainMeasure (ball (0 : Domain) r)) (1 : ℝ)) x = c
  simp only [hy, Function.const_apply, mul_one]

theorem integralL_constantL (r c : ℝ) :
    integralL r (constantL r c) = (domainMeasure (ball (0 : Domain) r)).real univ * c := by
  rw [integralL_apply, integral_congr_ae (constantL_ae r c), integral_const, smul_eq_mul]

def meanL (r : ℝ) : ScalarL2 r →L[ℝ] ℝ := ((domainMeasure (ball (0 : Domain) r)).real univ)⁻¹ • integralL r

def centerL (r : ℝ) : ScalarL2 r →L[ℝ] ScalarL2 r :=
  ContinuousLinearMap.id ℝ _ - (constantL r).comp (meanL r)

theorem centerL_apply (r : ℝ) (f : ScalarL2 r) : centerL r f = f-constantL r (meanL r f) := rfl

theorem ball_volume_pos {r : ℝ} (hr : 0 < r) : 0 < (domainMeasure (ball (0 : Domain) r)).real univ := by
  rw [domainMeasure, measureReal_restrict_apply MeasurableSet.univ, univ_inter, measureReal_def]
  exact ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨0, mem_ball_self hr⟩).ne' measure_ball_lt_top.ne

theorem integralL_centerL {r : ℝ} (hr : 0 < r) (f : ScalarL2 r) : integralL r (centerL r f) = 0 := by
  rw [centerL_apply, map_sub, integralL_constantL]
  change integralL r f - (domainMeasure (ball (0 : Domain) r)).real univ *
    (((domainMeasure (ball (0 : Domain) r)).real univ)⁻¹ * integralL r f) = 0
  rw [← mul_assoc, mul_inv_cancel₀ (ball_volume_pos hr).ne', one_mul, sub_self]

theorem centerL_of_integral_zero (r : ℝ) (f : ScalarL2 r) (hf : integralL r f = 0) : centerL r f = f := by
  rw [centerL_apply]
  change f-constantL r (((domainMeasure (ball (0 : Domain) r)).real univ)⁻¹ * integralL r f) = f
  rw [hf,mul_zero,map_zero,sub_zero]

def centeredPolynomial (r : ℝ) (p : Poly (Fin 4)) : Poly (Fin 4) := p-C (meanL r (polynomialL2 r p))

theorem centeredPolynomial_L2 (r : ℝ) (p : Poly (Fin 4)) :
    polynomialL2 r (centeredPolynomial r p) = centerL r (polynomialL2 r p) := by
  apply Lp.ext
  filter_upwards [polynomialL2_ae r (centeredPolynomial r p), polynomialL2_ae r p,
    Lp.coeFn_sub (polynomialL2 r p) (constantL r (meanL r (polynomialL2 r p))),
    constantL_ae r (meanL r (polynomialL2 r p))] with x hp hq hs hc
  rw [hp]
  change realize (centeredPolynomial r p) x =
    (polynomialL2 r p-constantL r (meanL r (polynomialL2 r p))) x
  rw [hs]
  change _ = polynomialL2 r p x - constantL r (meanL r (polynomialL2 r p)) x
  rw [hq,hc]
  simp only [centeredPolynomial, realize, evaluate, map_sub, eval_C]

theorem exists_mean_zero_polynomial_sequence {r : ℝ} (hr : 0 < r) (f : ScalarL2 r)
    (hf : (∫ x, f x ∂domainMeasure (ball (0 : Domain) r)) = 0) :
    ∃ p : ℕ → Poly (Fin 4),
      (∀ n, (∫ x, realize (p n) x ∂domainMeasure (ball (0 : Domain) r)) = 0) ∧
      Tendsto (fun n => polynomialL2 r (p n)) atTop (𝓝 f) := by
  obtain ⟨p,hp⟩ := exists_polynomial_sequence r f
  refine ⟨fun n => centeredPolynomial r (p n), ?_, ?_⟩
  · intro n
    have he := integralL_centerL hr (polynomialL2 r (p n))
    rw [← centeredPolynomial_L2, integralL_apply, integral_congr_ae (polynomialL2_ae r (centeredPolynomial r (p n)))] at he
    exact he
  · have he : centerL r f = f := centerL_of_integral_zero r f ((integralL_apply r f).trans hf)
    have hlim := ((centerL r).continuous.tendsto f).comp hp
    rw [he] at hlim
    exact hlim.congr' (Eventually.of_forall fun n => (centeredPolynomial_L2 r (p n)).symm)

end
end YangMillsUniqueness.Spatial.MeanZeroPolynomialBallDensity
