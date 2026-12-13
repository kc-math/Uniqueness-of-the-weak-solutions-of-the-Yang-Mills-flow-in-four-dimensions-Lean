import YangMillsUniqueness.Spatial.PolynomialBallDensity
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Sequences

/-!
# Actual scalar polynomial density and exact mean-zero approximation in ball L3

The proved compact polynomial algebra and bounded continuous L3 density
supply genuine polynomial forcing approximations. Continuous subtraction
of the actual ball mean makes each approximant exactly compatible.
No L3 Hessian estimate or elliptic inverse is assumed or concluded.
-/

namespace YangMillsUniqueness.Spatial.PolynomialBallLpDensity
noncomputable section
open MeasureTheory Geometry Set Metric Filter MvPolynomial
open WeakCoulombAlignment PolynomialNeumannAlgebra PolynomialNeumannCalculus
open scoped ENNReal Topology BoundedContinuousFunction
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3/2) := ⟨by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
    (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ∞))]
  norm_num⟩
local instance : ENNReal.HolderConjugate (3/2) 3 := ⟨by
  rw [ENNReal.inv_div (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
    (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0)), div_eq_mul_inv, inv_one]
  calc
    2 * (3 : ℝ≥0∞)⁻¹ + 3⁻¹ = (2+1) * (3 : ℝ≥0∞)⁻¹ := by rw [add_mul, one_mul]
    _ = 1 := by
      norm_num
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

abbrev ScalarL3 (r : ℝ) := Lp ℝ 3 (domainMeasure (ball (0 : Domain) r))

theorem polynomial_memLp (r : ℝ) (p : Poly (Fin 4)) :
    MemLp (realize p) 3 (domainMeasure (ball (0 : Domain) r)) :=
  (CoordinateCurvature.memLp_restrict_compact (realize p) (contDiff_realize p).continuous
    (closedBall 0 r) (isCompact_closedBall 0 r) 3).mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)

def polynomialL3 (r : ℝ) (p : Poly (Fin 4)) : ScalarL3 r :=
  (polynomial_memLp r p).toLp (realize p)

theorem polynomialL3_ae (r : ℝ) (p : Poly (Fin 4)) :
    polynomialL3 r p =ᵐ[domainMeasure (ball (0 : Domain) r)] realize p := MemLp.coeFn_toLp _

theorem bounded_continuous_mem_closure (r : ℝ) (g : Domain →ᵇ ℝ) :
    BoundedContinuousFunction.toLp 3 (domainMeasure (ball (0 : Domain) r)) ℝ g ∈
      closure (Set.range (polynomialL3 r)) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let μ := domainMeasure (ball (0 : Domain) r)
  let M : ℝ := (measureUnivNNReal μ : ℝ) ^ ((3 : ℝ≥0∞).toReal⁻¹)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let δ := ε/(M+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let gc : C(PolynomialBallDensity.CompactBall r, ℝ) := ⟨fun x => g x.val, g.continuous.comp continuous_subtype_val⟩
  obtain ⟨p,hp⟩ := (PolynomialBallDensity.compact_polynomial_dense r).exists_dist_lt gc hδ
  have hp' : dist (PolynomialBallDensity.compactEvaluation r p) gc < δ := by simpa only [dist_comm] using hp
  refine ⟨polynomialL3 r p, ⟨p,rfl⟩, ?_⟩
  have hb : ‖polynomialL3 r p - BoundedContinuousFunction.toLp 3 μ ℝ g‖ ≤ M*δ := by
    apply Lp.norm_le_of_ae_bound hδ.le
    filter_upwards [polynomialL3_ae r p, BoundedContinuousFunction.coeFn_toLp 3 μ ℝ g,
      Lp.coeFn_sub (polynomialL3 r p) (BoundedContinuousFunction.toLp 3 μ ℝ g),
      ae_restrict_mem (μ := (volume : Measure Domain)) measurableSet_ball] with x hpol hg hx hxball
    rw [hx]
    change ‖polynomialL3 r p x - BoundedContinuousFunction.toLp 3 μ ℝ g x‖ ≤ δ
    rw [hpol,hg]
    have he := ContinuousMap.dist_apply_le_dist (f := PolynomialBallDensity.compactEvaluation r p) (g := gc) ⟨x,ball_subset_closedBall hxball⟩
    rw [PolynomialBallDensity.compactEvaluation_apply] at he
    exact he.trans hp'.le
  rw [dist_eq_norm, norm_sub_rev]
  have hlt : M*δ < (M+1)*δ := mul_lt_mul_of_pos_right (by linarith) hδ
  have he : (M+1)*δ = ε := by dsimp [δ]; field_simp
  exact hb.trans_lt (hlt.trans_eq he)

theorem polynomialL3_denseRange (r : ℝ) : DenseRange (polynomialL3 r) := by
  have h := BoundedContinuousFunction.toLp_denseRange ℝ
    (domainMeasure (ball (0 : Domain) r)) (p := 3) ℝ (by norm_num : (3 : ℝ≥0∞) ≠ ∞)
  apply dense_iff_closure_eq.mpr
  apply Set.eq_univ_of_univ_subset
  rw [← h.closure_range]
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨g,rfl⟩
  exact bounded_continuous_mem_closure r g


theorem exists_polynomial_sequence (r : ℝ) (f : ScalarL3 r) :
    ∃ p : ℕ → Poly (Fin 4), Tendsto (fun n => polynomialL3 r (p n)) atTop (𝓝 f) := by
  obtain ⟨u,hu,hlim⟩ := mem_closure_iff_seq_limit.mp ((polynomialL3_denseRange r) f)
  choose p hp using hu
  exact ⟨p,hlim.congr' (Eventually.of_forall fun n => (hp n).symm)⟩

def integralL (r : ℝ) : ScalarL3 r →L[ℝ] ℝ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing (domainMeasure (ball (0 : Domain) r)) (3/2) 3
    (Lp.const (3/2) (domainMeasure (ball (0 : Domain) r)) (1 : ℝ))

theorem integralL_apply (r : ℝ) (f : ScalarL3 r) : integralL r f = ∫ x, f x ∂domainMeasure (ball (0 : Domain) r) := by
  rw [integralL, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := (3/2 : ℝ≥0∞)) (μ := domainMeasure (ball (0 : Domain) r)) (c := (1 : ℝ))] with x hx
  simp only [ContinuousLinearMap.lsmul_apply, hx, Function.const_apply, one_smul]

def constantL (r : ℝ) : ℝ →L[ℝ] ScalarL3 r :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (Lp.const 3 (domainMeasure (ball (0 : Domain) r)) (1 : ℝ))

theorem constantL_ae (r c : ℝ) : constantL r c =ᵐ[domainMeasure (ball (0 : Domain) r)] fun _ => c := by
  filter_upwards [Lp.coeFn_smul c (Lp.const 3 (domainMeasure (ball (0 : Domain) r)) (1 : ℝ)),
    Lp.coeFn_const (p := (3 : ℝ≥0∞)) (μ := domainMeasure (ball (0 : Domain) r)) (c := (1 : ℝ))] with x hx hy
  change (c • Lp.const 3 (domainMeasure (ball (0 : Domain) r)) (1 : ℝ)) x = c
  rw [hx]
  change c * (Lp.const 3 (domainMeasure (ball (0 : Domain) r)) (1 : ℝ)) x = c
  simp only [hy, Function.const_apply, mul_one]

theorem integralL_constantL (r c : ℝ) :
    integralL r (constantL r c) = (domainMeasure (ball (0 : Domain) r)).real univ * c := by
  rw [integralL_apply, integral_congr_ae (constantL_ae r c), integral_const, smul_eq_mul]

def meanL (r : ℝ) : ScalarL3 r →L[ℝ] ℝ := ((domainMeasure (ball (0 : Domain) r)).real univ)⁻¹ • integralL r

def centerL (r : ℝ) : ScalarL3 r →L[ℝ] ScalarL3 r :=
  ContinuousLinearMap.id ℝ _ - (constantL r).comp (meanL r)

theorem centerL_apply (r : ℝ) (f : ScalarL3 r) : centerL r f = f-constantL r (meanL r f) := rfl

theorem ball_volume_pos {r : ℝ} (hr : 0 < r) : 0 < (domainMeasure (ball (0 : Domain) r)).real univ := by
  rw [domainMeasure, measureReal_restrict_apply MeasurableSet.univ, univ_inter, measureReal_def]
  exact ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨0, mem_ball_self hr⟩).ne' measure_ball_lt_top.ne

theorem integralL_centerL {r : ℝ} (hr : 0 < r) (f : ScalarL3 r) : integralL r (centerL r f) = 0 := by
  rw [centerL_apply, map_sub, integralL_constantL]
  change integralL r f - (domainMeasure (ball (0 : Domain) r)).real univ *
    (((domainMeasure (ball (0 : Domain) r)).real univ)⁻¹ * integralL r f) = 0
  rw [← mul_assoc, mul_inv_cancel₀ (ball_volume_pos hr).ne', one_mul, sub_self]

theorem centerL_of_integral_zero (r : ℝ) (f : ScalarL3 r) (hf : integralL r f = 0) : centerL r f = f := by
  rw [centerL_apply]
  change f-constantL r (((domainMeasure (ball (0 : Domain) r)).real univ)⁻¹ * integralL r f) = f
  rw [hf,mul_zero,map_zero,sub_zero]

def centeredPolynomial (r : ℝ) (p : Poly (Fin 4)) : Poly (Fin 4) := p-C (meanL r (polynomialL3 r p))

theorem centeredPolynomial_L3 (r : ℝ) (p : Poly (Fin 4)) :
    polynomialL3 r (centeredPolynomial r p) = centerL r (polynomialL3 r p) := by
  apply Lp.ext
  filter_upwards [polynomialL3_ae r (centeredPolynomial r p), polynomialL3_ae r p,
    Lp.coeFn_sub (polynomialL3 r p) (constantL r (meanL r (polynomialL3 r p))),
    constantL_ae r (meanL r (polynomialL3 r p))] with x hp hq hs hc
  rw [hp]
  change realize (centeredPolynomial r p) x =
    (polynomialL3 r p-constantL r (meanL r (polynomialL3 r p))) x
  rw [hs]
  change _ = polynomialL3 r p x - constantL r (meanL r (polynomialL3 r p)) x
  rw [hq,hc]
  simp only [centeredPolynomial, realize, evaluate, map_sub, eval_C]

theorem exists_mean_zero_polynomial_sequence {r : ℝ} (hr : 0 < r) (f : ScalarL3 r)
    (hf : (∫ x, f x ∂domainMeasure (ball (0 : Domain) r)) = 0) :
    ∃ p : ℕ → Poly (Fin 4),
      (∀ n, (∫ x, realize (p n) x ∂domainMeasure (ball (0 : Domain) r)) = 0) ∧
      Tendsto (fun n => polynomialL3 r (p n)) atTop (𝓝 f) := by
  obtain ⟨p,hp⟩ := exists_polynomial_sequence r f
  refine ⟨fun n => centeredPolynomial r (p n), ?_, ?_⟩
  · intro n
    have he := integralL_centerL hr (polynomialL3 r (p n))
    rw [← centeredPolynomial_L3, integralL_apply, integral_congr_ae (polynomialL3_ae r (centeredPolynomial r (p n)))] at he
    exact he
  · have he : centerL r f = f := centerL_of_integral_zero r f ((integralL_apply r f).trans hf)
    have hlim := ((centerL r).continuous.tendsto f).comp hp
    rw [he] at hlim
    exact hlim.congr' (Eventually.of_forall fun n => (centeredPolynomial_L3 r (p n)).symm)


end
end YangMillsUniqueness.Spatial.PolynomialBallLpDensity
