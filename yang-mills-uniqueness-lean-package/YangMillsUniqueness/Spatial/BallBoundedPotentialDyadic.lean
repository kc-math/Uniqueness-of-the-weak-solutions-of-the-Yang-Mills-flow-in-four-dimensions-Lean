import YangMillsUniqueness.Spatial.BallSubcriticalSobolevWeak
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# Nested ball means for bounded-potential estimates

The actual ordinary means of a smooth field on nested balls satisfy a
quantitative difference estimate derived from the proved same-ball
Poincare inequality. This is a genuine oscillation estimate, not an
assumed Morrey or bounded-potential embedding.
-/

namespace YangMillsUniqueness.Spatial.BallBoundedPotentialDyadic
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 12) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ}

theorem ball_volume_pos (c : Domain) {r : ℝ} (hr : 0 < r) :
    0 < (domainMeasure (ball c r)).real univ := by
  rw [domainMeasure, measureReal_restrict_apply MeasurableSet.univ, univ_inter, measureReal_def]
  exact ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨c, mem_ball_self hr⟩).ne'
    measure_ball_lt_top.ne

theorem continuous_memLp_ball {V : Type*} [NormedAddCommGroup V]
    (c : Domain) (r : ℝ) (f : Domain → V) (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (domainMeasure (ball c r)) :=
  (CoordinateCurvature.memLp_restrict_compact f hf (closedBall c r)
    (isCompact_closedBall c r) p).mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)

theorem mean_sub_const (c : Domain) {s : ℝ} (hs : 0 < s)
    (f : Domain → MatrixFiber rank) (hf : Continuous f) (a : MatrixFiber rank) :
    mean (domainMeasure (ball c s)) f - a =
      mean (domainMeasure (ball c s)) (fun x => f x - a) := by
  let μ := domainMeasure (ball c s)
  have hv : μ.real univ ≠ 0 := (ball_volume_pos c hs).ne'
  have hi : Integrable f μ := (continuous_memLp_ball c s f hf 2).integrable (by norm_num)
  dsimp [mean]
  rw [integral_sub hi (integrable_const a), smul_sub, integral_const,
    smul_smul, inv_mul_cancel₀ hv, one_smul]

theorem norm_mean_sq_le (c : Domain) {s : ℝ} (hs : 0 < s)
    (f : Domain → MatrixFiber rank) (hf : Continuous f) :
    ‖mean (domainMeasure (ball c s)) f‖^2 ≤
      ((domainMeasure (ball c s)).real univ)⁻¹ * ∫ x in ball c s, ‖f x‖^2 := by
  let μ := domainMeasure (ball c s)
  have hv : μ.real univ ≠ 0 := (ball_volume_pos c hs).ne'
  have h := BallPoincare.norm_integral_sq_le (continuous_memLp_ball c s f hf 2)
  have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg ((μ.real univ)⁻¹))
  change ‖(μ.real univ)⁻¹ • (∫ x, f x ∂μ)‖^2 ≤ (μ.real univ)⁻¹ * _
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (show 0 ≤ μ.real univ by positivity)), mul_pow]
  change (μ.real univ)⁻¹ ^ 2 * ‖∫ x, f x ∂μ‖ ^ 2 ≤ (μ.real univ)⁻¹ * _
  convert hmul using 1
  field_simp
  rfl

theorem norm_mean_le_of_bound (c : Domain) {s : ℝ} (hs : 0 < s)
    (f : Domain → MatrixFiber rank) (M : ℝ)
    (hM : ∀ x ∈ ball c s, ‖f x‖ ≤ M) :
    ‖mean (domainMeasure (ball c s)) f‖ ≤ M := by
  let μ := domainMeasure (ball c s)
  have hv : μ.real univ ≠ 0 := (ball_volume_pos c hs).ne'
  have hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ M := by
    filter_upwards [self_mem_ae_restrict measurableSet_ball] with x hx
    exact hM x hx
  have hi := norm_integral_le_of_norm_le_const hb
  change ‖(μ.real univ)⁻¹ • (∫ x, f x ∂μ)‖ ≤ M
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (show 0 ≤ μ.real univ by positivity))]
  apply (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr (show 0 ≤ μ.real univ by positivity))).trans_eq
  field_simp

/-- Shrinking ordinary ball means recover the actual value of a continuous
field, without an almost-everywhere representative choice. -/
theorem mean_tendsto_value (c : Domain) (s : ℕ → ℝ) (hs : ∀ n, 0 < s n)
    (hslim : Tendsto s atTop (𝓝 0)) (f : Domain → MatrixFiber rank) (hf : Continuous f) :
    Tendsto (fun n => mean (domainMeasure (ball c (s n))) f) atTop (𝓝 (f c)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hfδ⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := c)) (ε/2) (by positivity)
  have he : ∀ᶠ n in atTop, s n < δ := (tendsto_order.mp hslim).2 δ hδ
  filter_upwards [he] with n hn
  rw [dist_eq_norm, mean_sub_const c (hs n) f hf (f c)]
  apply (norm_mean_le_of_bound c (hs n) (fun x => f x-f c) (ε/2) ?_).trans_lt (by linarith)
  intro x hx
  have hxδ : dist x c < δ := (mem_ball.mp hx).trans hn
  exact le_of_lt (by simpa only [dist_eq_norm] using hfδ hxδ)

theorem nested_mean_difference_sq (c : Domain) {s r : ℝ}
    (hs : 0 < s) (hsr : s ≤ r) (f : Domain → MatrixFiber rank) (hf : ContDiff ℝ 1 f) :
    ‖mean (domainMeasure (ball c s)) f - mean (domainMeasure (ball c r)) f‖^2 ≤
      64 * r^2 * ((domainMeasure (ball c s)).real univ)⁻¹ *
        ∫ x in ball c r, ‖coordinateGradient f x‖^2 := by
  let a := mean (domainMeasure (ball c r)) f
  have hp := matrix_ball_poincare c (hs.trans_le hsr) hf
  have hi : IntegrableOn (fun x => ‖f x-a‖^2) (ball c r) volume :=
    (((hf.continuous.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have hsub : ball c s ⊆ ball c r := ball_subset_ball hsr
  have hm : (∫ x in ball c s, ‖f x-a‖^2) ≤ ∫ x in ball c r, ‖f x-a‖^2 :=
    setIntegral_mono_set hi (Eventually.of_forall fun x => sq_nonneg _) hsub.eventuallyLE
  rw [mean_sub_const c hs f hf.continuous a]
  exact (norm_mean_sq_le c hs (fun x => f x-a) (hf.continuous.sub continuous_const)).trans
    ((mul_le_mul_of_nonneg_left (hm.trans hp) (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans_eq (by
      simp only [Measure.real]
      ring))

/-- The smaller ball need not have the same centre. This allows nested
balls approaching a point of the original ball while retaining its scale. -/
theorem included_mean_difference_sq (c d : Domain) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hsub : ball d s ⊆ ball c r)
    (f : Domain → MatrixFiber rank) (hf : ContDiff ℝ 1 f) :
    ‖mean (domainMeasure (ball d s)) f - mean (domainMeasure (ball c r)) f‖^2 ≤
      64 * r^2 * ((domainMeasure (ball d s)).real univ)⁻¹ *
        ∫ x in ball c r, ‖coordinateGradient f x‖^2 := by
  let a := mean (domainMeasure (ball c r)) f
  have hp := matrix_ball_poincare c hr hf
  have hi : IntegrableOn (fun x => ‖f x-a‖^2) (ball c r) volume :=
    (((hf.continuous.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have hm : (∫ x in ball d s, ‖f x-a‖^2) ≤ ∫ x in ball c r, ‖f x-a‖^2 :=
    setIntegral_mono_set hi (Eventually.of_forall fun x => sq_nonneg _) hsub.eventuallyLE
  rw [mean_sub_const d hs f hf.continuous a]
  exact (norm_mean_sq_le d hs (fun x => f x-a) (hf.continuous.sub continuous_const)).trans
    ((mul_le_mul_of_nonneg_left (hm.trans hp) (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans_eq (by
      simp only [Measure.real]
      ring))

/-- The actual finite-volume Holder gain at exponents 12 and 2, written
as a bound on the genuine squared Bochner norm integral. -/
theorem integral_sq_le_twelve {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (c : Domain) (r : ℝ) (g : Domain → V) (hg : Continuous g) :
    (∫ x in ball c r, ‖g x‖^2) ≤
      ((domainMeasure (ball c r)).real univ) ^ (5/6 : ℝ) *
        (eLpNorm g 12 (domainMeasure (ball c r))).toReal ^ 2 := by
  let μ := domainMeasure (ball c r)
  have h2 := continuous_memLp_ball c r g hg 2
  have h12 := continuous_memLp_ball c r g hg 12
  let q : Lp V 2 μ := h2.toLp g
  have hn : ‖q‖^2 = ∫ x in ball c r, ‖g x‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
  have hbound := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (f := g)
    (by norm_num : (2 : ℝ≥0∞) ≤ 12) hg.aestronglyMeasurable
  have hfin : eLpNorm g 12 μ * μ univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (12 : ℝ≥0∞).toReal) ≠ ∞ := by
    exact ENNReal.mul_ne_top h12.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by
        change (volume.restrict (ball c r)) univ ≠ ∞
        simpa using (measure_ball_lt_top (x := c) (r := r)).ne))
  have hreal := ENNReal.toReal_mono hfin hbound
  have hq : ‖q‖ = (eLpNorm g 2 μ).toReal := Lp.norm_toLp g h2
  rw [← hq, ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hreal
  have hpow := pow_le_pow_left₀ (norm_nonneg q) hreal 2
  rw [mul_pow] at hpow
  rw [← hn]
  apply hpow.trans_eq
  rw [mul_comm, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (μ univ).toReal)]
  norm_num
  rfl

theorem nested_mean_difference_twelve_sq (c : Domain) {s r : ℝ}
    (hs : 0 < s) (hsr : s ≤ r) (f : Domain → MatrixFiber rank) (hf : ContDiff ℝ 1 f) :
    ‖mean (domainMeasure (ball c s)) f - mean (domainMeasure (ball c r)) f‖^2 ≤
      64 * r^2 * ((domainMeasure (ball c s)).real univ)⁻¹ *
        ((domainMeasure (ball c r)).real univ) ^ (5/6 : ℝ) *
        (eLpNorm (coordinateGradient f) 12 (domainMeasure (ball c r))).toReal ^ 2 := by
  apply (nested_mean_difference_sq c hs hsr f hf).trans
  have h := mul_le_mul_of_nonneg_left
    (integral_sq_le_twelve c r (coordinateGradient f) (continuous_coordinateGradient hf))
    (show 0 ≤ 64*r^2*((domainMeasure (ball c s)).real univ)⁻¹ by positivity)
  simpa only [mul_assoc] using h

theorem included_mean_difference_twelve_sq (c d : Domain) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hsub : ball d s ⊆ ball c r)
    (f : Domain → MatrixFiber rank) (hf : ContDiff ℝ 1 f) :
    ‖mean (domainMeasure (ball d s)) f - mean (domainMeasure (ball c r)) f‖^2 ≤
      64 * r^2 * ((domainMeasure (ball d s)).real univ)⁻¹ *
        ((domainMeasure (ball c r)).real univ) ^ (5/6 : ℝ) *
        (eLpNorm (coordinateGradient f) 12 (domainMeasure (ball c r))).toReal ^ 2 := by
  apply (included_mean_difference_sq c d hs hr hsub f hf).trans
  have h := mul_le_mul_of_nonneg_left
    (integral_sq_le_twelve c r (coordinateGradient f) (continuous_coordinateGradient hf))
    (show 0 ≤ 64*r^2*((domainMeasure (ball d s)).real univ)⁻¹ by positivity)
  simpa only [mul_assoc] using h

end
end YangMillsUniqueness.Spatial.BallBoundedPotentialDyadic
