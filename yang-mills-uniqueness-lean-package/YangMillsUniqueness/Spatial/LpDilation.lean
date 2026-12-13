import YangMillsUniqueness.Spatial.LpMollification
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Actual dilation of global L2 fields

Positive affine dilations have their Haar Jacobian computed explicitly.
The resulting composition operator acts on genuine L2 classes and tends
strongly to the identity when its scale tends to one.
-/

namespace YangMillsUniqueness.Spatial.LpDilation

noncomputable section
open MeasureTheory Geometry Filter Set
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

/-- Dilation about `c`, with scale `t`. -/
def dilate (c : Domain) (t : ℝ) (x : Domain) : Domain := c + t • (x - c)

theorem continuous_dilate (c : Domain) (t : ℝ) : Continuous (dilate c t) :=
  by fun_prop [dilate]

@[simp] theorem dilate_one (c x : Domain) : dilate c 1 x = x := by simp [dilate]

theorem dilate_inv_dilate (c : Domain) {t : ℝ} (ht : 0 < t) (x : Domain) :
    dilate c t⁻¹ (dilate c t x) = x := by simp [dilate, smul_smul, ht.ne']

/-- The inverse fourth-power Jacobian for pullback of four-dimensional volume. -/
theorem map_dilate (c : Domain) {t : ℝ} (ht : 0 < t) :
    Measure.map (dilate c t) (volume : Measure Domain) =
      ENNReal.ofReal (t⁻¹ ^ 4) • volume := by
  have hf : dilate c t = (fun x : Domain => c + x) ∘
      ((fun x : Domain => t • x) ∘ (fun x : Domain => x + (-c))) := by
    ext x
    simp [dilate, sub_eq_add_neg]
  rw [hf, ← Measure.map_map (g := fun x : Domain => c + x)
    (f := (fun x : Domain => t • x) ∘ (fun x : Domain => x + (-c)))
    (by fun_prop) (by fun_prop),
    ← Measure.map_map (g := fun x : Domain => t • x)
      (f := fun x : Domain => x + (-c)) (by fun_prop) (by fun_prop),
    map_add_right_eq_self, Measure.map_addHaar_smul volume ht.ne', Measure.map_smul _ (by fun_prop),
    map_add_left_eq_self]
  congr 2
  simp [Domain, finrank_euclideanSpace, inv_pow,
    abs_of_pos (inv_pos.mpr (pow_pos ht 4))]

theorem quasiMeasurePreserving_dilate (c : Domain) {t : ℝ} (ht : 0 < t) :
    QuasiMeasurePreserving (dilate c t) volume volume := by
  refine ⟨(continuous_dilate c t).measurable, ?_⟩
  rw [map_dilate c ht]
  exact Measure.smul_absolutelyContinuous

variable {V : Type*} [NormedAddCommGroup V]

theorem memLp_comp_dilate (c : Domain) {t : ℝ} (ht : 0 < t)
    {f : Domain → V} (hf : MemLp f 2 volume) : MemLp (f ∘ dilate c t) 2 volume := by
  apply MemLp.comp_of_map _ (continuous_dilate c t).measurable.aemeasurable
  rw [map_dilate c ht]
  exact hf.smul_measure ENNReal.ofReal_ne_top

/-- The L2 class of the actual composition with a positive dilation. -/
def dilateLp (c : Domain) (t : ℝ) (ht : 0 < t)
    (q : Lp V 2 (volume : Measure Domain)) : Lp V 2 (volume : Measure Domain) :=
  (memLp_comp_dilate c ht (Lp.memLp q)).toLp (q ∘ dilate c t)

theorem dilateLp_ae (c : Domain) (t : ℝ) (ht : 0 < t)
    (q : Lp V 2 (volume : Measure Domain)) :
    dilateLp c t ht q =ᵐ[volume] q ∘ dilate c t :=
  (memLp_comp_dilate c ht (Lp.memLp q)).coeFn_toLp

theorem dilateLp_sub (c : Domain) (t : ℝ) (ht : 0 < t)
    (q w : Lp V 2 (volume : Measure Domain)) :
    dilateLp c t ht (q - w) = dilateLp c t ht q - dilateLp c t ht w := by
  apply Lp.ext
  filter_upwards [dilateLp_ae c t ht (q-w), dilateLp_ae c t ht q,
    dilateLp_ae c t ht w, Lp.coeFn_sub (dilateLp c t ht q) (dilateLp c t ht w),
    (quasiMeasurePreserving_dilate c ht).ae_eq_comp (Lp.coeFn_sub q w)] with x h₁ h₂ h₃ h₄ h₅
  simpa only [Function.comp_apply, Pi.sub_apply, h₁, h₂, h₃, h₄] using h₅

variable [InnerProductSpace ℝ V]

/-- The squared L2 norm is its actual square integral. -/
theorem norm_sq_eq_integral (q : Lp V 2 (volume : Measure Domain)) :
    ‖q‖ ^ 2 = ∫ x, ‖q x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem norm_dilateLp_sq (c : Domain) (t : ℝ) (ht : 0 < t)
    (q : Lp V 2 (volume : Measure Domain)) :
    ‖dilateLp c t ht q‖ ^ 2 = t⁻¹ ^ 4 * ‖q‖ ^ 2 := by
  rw [norm_sq_eq_integral, norm_sq_eq_integral]
  calc
    _ = ∫ x, ‖q (dilate c t x)‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [dilateLp_ae c t ht q] with x hx
      rw [hx]
      rfl
    _ = ∫ x, ‖q x‖ ^ 2 ∂Measure.map (dilate c t) volume := by
      symm
      apply integral_map (continuous_dilate c t).measurable.aemeasurable
      rw [map_dilate c ht]
      exact ((Lp.memLp q).smul_measure ENNReal.ofReal_ne_top).aestronglyMeasurable.norm.pow 2
    _ = _ := by
      rw [map_dilate c ht, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
      rfl

theorem norm_dilateLp (c : Domain) (t : ℝ) (ht : 0 < t)
    (q : Lp V 2 (volume : Measure Domain)) :
    ‖dilateLp c t ht q‖ = t⁻¹ ^ 2 * ‖q‖ := by
  have hs := norm_dilateLp_sq c t ht q
  have he : (t⁻¹ ^ 2 * ‖q‖) ^ 2 = ‖dilateLp c t ht q‖ ^ 2 := by
    rw [hs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp he.symm

theorem norm_dilateLp_le (c : Domain) (t : ℝ) (ht : 0 < t) (ht₂ : 1 / 2 ≤ t)
    (q : Lp V 2 (volume : Measure Domain)) : ‖dilateLp c t ht q‖ ≤ 4 * ‖q‖ := by
  rw [norm_dilateLp]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hi : t⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ ht (by norm_num : (0 : ℝ) < 2)]
    simpa only [one_div] using ht₂
  nlinarith [inv_nonneg.mpr ht.le]


omit [InnerProductSpace ℝ V] in
/-- A raw representative remains identifiable after dilation; null sets
pull back to null sets by the computed positive Haar Jacobian. -/
theorem dilateLp_toLp_ae (c : Domain) (t : ℝ) (ht : 0 < t)
    {f : Domain → V} (hf : MemLp f 2 volume) :
    dilateLp c t ht (hf.toLp f) =ᵐ[volume] f ∘ dilate c t :=
  (dilateLp_ae c t ht (hf.toLp f)).trans
    ((quasiMeasurePreserving_dilate c ht).ae_eq_comp hf.coeFn_toLp)

/-- For a continuous compactly supported field, dilation convergence
follows from an actual common compact support and dominated convergence. -/
theorem dilateLp_toLp_tendsto (c : Domain) {t : ℕ → ℝ}
    (ht : ∀ n, 0 < t n) (htend : Tendsto t atTop (𝓝 1))
    {f : Domain → V} (hf : Continuous f) (hs : HasCompactSupport f)
    (hm : MemLp f 2 volume) :
    Tendsto (fun n => dilateLp c (t n) (ht n) (hm.toLp f)) atTop
      (𝓝 (hm.toLp f)) := by
  obtain ⟨R, hR, hRbound⟩ := hs.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hf
  have hB0 : 0 ≤ B := (norm_nonneg (f c)).trans (hB c)
  let K : Set Domain := Metric.closedBall c (2 * (R + ‖c‖))
  have hfzero {x : Domain} (hx : R + ‖c‖ < ‖x-c‖) : f x = 0 := by
    by_contra hn
    have hnorm := hRbound x (subset_tsupport f hn)
    have htriangle := norm_sub_le x c
    linarith
  have hhalf : ∀ᶠ n in atTop, 1 / 2 ≤ t n :=
    htend.eventually (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hdom : ∀ᶠ n in atTop, ∀ᵐ x ∂(volume : Measure Domain),
      ‖‖f (dilate c (t n) x) - f x‖ ^ 2‖ ≤
        K.indicator (fun _ => (2*B)^2) x := by
    filter_upwards [hhalf] with n hn
    filter_upwards with x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
      have hnorm : ‖f (dilate c (t n) x) - f x‖ ≤ 2 * B :=
        (norm_sub_le _ _).trans (by linarith [hB (dilate c (t n) x), hB x])
      nlinarith [norm_nonneg (f (dilate c (t n) x) - f x)]
    · have hxnorm : 2 * (R + ‖c‖) < ‖x - c‖ := by
        simpa only [K, Metric.mem_closedBall, dist_eq_norm, not_le] using hx
      have hx0 : R + ‖c‖ < ‖x-c‖ := by linarith [norm_nonneg c]
      have htx : R + ‖c‖ < ‖dilate c (t n) x - c‖ := by
        simp only [dilate, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht n).le]
        nlinarith [norm_nonneg (x-c)]
      simp only [Set.indicator_of_notMem hx, hfzero hx0, hfzero htx, sub_self,
        norm_zero, zero_pow (by norm_num : 2 ≠ 0), le_refl]
  have hboundInt : Integrable (K.indicator (fun _ => (2*B)^2)) volume := by
    apply IntegrableOn.integrable_indicator _ measurableSet_closedBall
    exact integrableOn_const (isCompact_closedBall c (2 * (R + ‖c‖))).measure_lt_top.ne
  have hlim : Tendsto (fun n => ∫ x, ‖f (dilate c (t n) x) - f x‖ ^ 2)
      atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure Domain)) (f := fun _ => (0 : ℝ))
      (K.indicator (fun _ => (2*B)^2))
      (Filter.Eventually.of_forall fun n =>
        ((hf.comp (continuous_dilate c (t n))).sub hf).norm.pow 2 |>.aestronglyMeasurable)
      hdom
      hboundInt ?_
    · simpa only [integral_zero, Function.comp_def, Pi.sub_def, Pi.pow_apply] using h
    · filter_upwards with x
      have hd : Tendsto (fun n => dilate c (t n) x) atTop (𝓝 x) := by
        simpa only [dilate, one_smul, add_sub_cancel] using
          (tendsto_const_nhds (x := c)).add (htend.smul (tendsto_const_nhds (x := x-c)))
      simpa only [Function.comp_def, Pi.sub_def, Pi.pow_apply, sub_self, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0)] using
        ((hf.continuousAt.tendsto.comp hd).sub (tendsto_const_nhds (x := f x))).norm.pow 2
  have heq (n : ℕ) :
      ‖dilateLp c (t n) (ht n) (hm.toLp f) - hm.toLp f‖ ^ 2 =
        ∫ x, ‖f (dilate c (t n) x) - f x‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (dilateLp c (t n) (ht n) (hm.toLp f)) (hm.toLp f),
      dilateLp_toLp_ae c (t n) (ht n) hm, hm.coeFn_toLp] with x hx hy hz
    simp only [hx, Pi.sub_apply, hy, hz, Function.comp_apply]
  have hsq : Tendsto (fun n =>
      ‖dilateLp c (t n) (ht n) (hm.toLp f) - hm.toLp f‖ ^ 2) atTop (𝓝 0) := by
    simpa only [heq] using hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using h

/-- Positive scales tending to one act strongly continuously on all
actual global L2 fields. Compact continuous density is proved in Mathlib;
no regularity or support hypothesis is imposed on `q`. -/
theorem dilateLp_tendsto (c : Domain) {t : ℕ → ℝ}
    (ht : ∀ n, 0 < t n) (htend : Tendsto t atTop (𝓝 1))
    (q : Lp V 2 (volume : Measure Domain)) :
    Tendsto (fun n => dilateLp c (t n) (ht n) q) atTop (𝓝 q) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨f, hs, hclose, hf, hm⟩ := (Lp.memLp q).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (show ENNReal.ofReal (ε / 12) ≠ 0 by positivity)
  let w : Lp V 2 (volume : Measure Domain) := hm.toLp f
  have hqw : ‖q-w‖ ≤ ε / 12 := by
    rw [Lp.norm_def]
    have he : eLpNorm (q-w) 2 volume = eLpNorm (fun x => q x-f x) 2 volume := by
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_sub q w, hm.coeFn_toLp] with x hx hy
      simp only [hx, Pi.sub_apply, w, hy]
    rw [he]
    simpa only [Pi.sub_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 12)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hclose
  have hw := dilateLp_toLp_tendsto c ht htend hf hs hm
  have hwclose : ∀ᶠ n in atTop, ‖dilateLp c (t n) (ht n) w - w‖ < ε / 2 :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hw).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))
  have hhalf : ∀ᶠ n in atTop, 1 / 2 ≤ t n :=
    htend.eventually (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hwclose, hhalf] with n hn ht₂
  rw [dist_eq_norm]
  have hfirst : ‖dilateLp c (t n) (ht n) q - dilateLp c (t n) (ht n) w‖ ≤
      4 * ‖q-w‖ := by
    rw [← dilateLp_sub]
    exact norm_dilateLp_le c (t n) (ht n) ht₂ (q-w)
  calc
    _ ≤ ‖dilateLp c (t n) (ht n) q - dilateLp c (t n) (ht n) w‖ +
          ‖dilateLp c (t n) (ht n) w - w‖ + ‖w-q‖ := by
      have h₁ := dist_triangle (dilateLp c (t n) (ht n) q)
        (dilateLp c (t n) (ht n) w) q
      have h₂ := dist_triangle (dilateLp c (t n) (ht n) w) w q
      simp only [dist_eq_norm] at h₁ h₂
      linarith
    _ < ε := by rw [norm_sub_rev w q]; linarith

end
end YangMillsUniqueness.Spatial.LpDilation
