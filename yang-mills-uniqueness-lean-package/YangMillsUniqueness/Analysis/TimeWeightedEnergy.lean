import YangMillsUniqueness.Analysis.SmallTime
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Removing the initial endpoint in time-weighted energy estimates

An integrable positive-time energy need not satisfy `t * Y t → 0` by
integrability alone. Here this limit is derived from its differential
inequality. Integrating the comparison over the starting time avoids an
unproved choice of a sequence of initial times. The geometric curvature
evolution and the differential energy inequality remain separate inputs.
-/

open Set MeasureTheory Filter
open scoped Topology

set_option maxHeartbeats 200000

namespace YangMillsUniqueness

/-- Average the starting-time comparison, without assuming an initial value
of `Y`. The derivative upper bound `R` is nonnegative and integrable. -/
theorem time_mul_le_integral_add_source
    {Y Y' R : ℝ → ℝ} {T t : ℝ} (ht : t ∈ Ioc 0 T)
    (hYc : ContinuousOn Y (Ioc 0 T))
    (hYd : ∀ u ∈ Ioo 0 T, HasDerivAt Y (Y' u) u)
    (hYr : ∀ u ∈ Ioo 0 T, Y' u ≤ R u)
    (hR : ∀ u ∈ Icc 0 T, 0 ≤ R u)
    (hYi : IntegrableOn Y (Icc 0 T))
    (hRi : IntegrableOn R (Icc 0 T)) :
    t * Y t ≤ (∫ u in Icc 0 t, Y u) + t * ∫ u in Icc 0 t, R u := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hbound (s : ℝ) (hs : s ∈ Ioc 0 t) :
      Y t ≤ Y s + ∫ u in Icc 0 t, R u := by
    have hst : Icc s t ⊆ Ioc 0 T := fun u hu =>
      ⟨hs.1.trans_le hu.1, hu.2.trans ht.2⟩
    have hd := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hs.2
      (hYc.mono hst)
      (fun u hu => (hYd u ⟨hs.1.trans hu.1, hu.2.trans_le ht.2⟩).hasDerivWithinAt)
      (hRi.mono_set (fun u hu => ⟨(hst hu).1.le, (hst hu).2⟩))
      (fun u hu => hYr u ⟨hs.1.trans hu.1, hu.2.trans_le ht.2⟩)
    have hi : (∫ u in s..t, R u) ≤ ∫ u in Icc 0 t, R u := by
      rw [intervalIntegral.integral_of_le hs.2, ← integral_Icc_eq_integral_Ioc]
      apply setIntegral_mono_set (hRi.mono_set hsub)
      · exact (ae_restrict_iff' measurableSet_Icc).2
          (Eventually.of_forall fun u hu => hR u (hsub hu))
      · exact Eventually.of_forall fun u hu => ⟨hs.1.le.trans hu.1, hu.2⟩
    linarith
  have hYi' : IntegrableOn Y (Ioc 0 t) :=
    hYi.mono_set (fun u hu => ⟨hu.1.le, hu.2.trans ht.2⟩)
  have hconst : IntegrableOn (fun _ : ℝ => ∫ u in Icc 0 t, R u) (Ioc 0 t) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hlow : IntegrableOn (fun _ : ℝ => Y t) (Ioc 0 t) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hupp : IntegrableOn (fun s => Y s + ∫ u in Icc 0 t, R u) (Ioc 0 t) :=
    hYi'.add hconst
  have hi := setIntegral_mono_on hlow hupp measurableSet_Ioc hbound
  simpa only [integral_add hYi' hconst, integral_const,
    smul_eq_mul, measureReal_restrict_apply_univ, Real.volume_real_Ioc,
    sub_zero, max_eq_left ht.1.le, ← integral_Icc_eq_integral_Ioc] using hi

/-- The scalar consequence of (4.14). No prescribed endpoint value or finite right limit of `Y` at zero,
nor a limit of `t * Y t`, is assumed. -/
theorem time_mul_energy_le_prefix_of_deriv_le
    {Y Y' : ℝ → ℝ} {T t C D : ℝ} (ht : t ∈ Ioc 0 T)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hY : ∀ u ∈ Icc 0 T, 0 ≤ Y u)
    (hYc : ContinuousOn Y (Ioc 0 T))
    (hYd : ∀ u ∈ Ioo 0 T, HasDerivAt Y (Y' u) u)
    (hineq : ∀ u ∈ Ioo 0 T, Y' u ≤ C * Y u + D)
    (hYi : IntegrableOn Y (Icc 0 T)) :
    t * Y t ≤ (1 + C * t) * (∫ u in Icc 0 t, Y u) + D * t ^ 2 := by
  have hi := time_mul_le_integral_add_source ht hYc hYd hineq
    (fun u hu => add_nonneg (mul_nonneg hC (hY u hu)) hD) hYi
    ((hYi.const_mul C).add (integrableOn_const measure_Icc_lt_top.ne))
  have hYit : IntegrableOn Y (Icc 0 t) := hYi.mono_set (Icc_subset_Icc_right ht.2)
  rw [integral_add (hYit.const_mul C) (integrableOn_const measure_Icc_lt_top.ne), integral_const_mul,
    integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
    Real.volume_real_Icc_of_le ht.1.le, sub_zero] at hi
  nlinarith [hi]

/-- The full limit (4.23) follows from the differential inequality and
integrability. It is not an extra assumption or only a sequential limit. -/
theorem time_mul_energy_tendsto_zero
    {Y Y' : ℝ → ℝ} {T C D : ℝ} (hT : 0 < T)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hY : ∀ u ∈ Icc 0 T, 0 ≤ Y u)
    (hYc : ContinuousOn Y (Ioc 0 T))
    (hYd : ∀ u ∈ Ioo 0 T, HasDerivAt Y (Y' u) u)
    (hineq : ∀ u ∈ Ioo 0 T, Y' u ≤ C * Y u + D)
    (hYi : IntegrableOn Y (Icc 0 T)) :
    Tendsto (fun t => t * Y t) (𝓝[Icc 0 T] 0) (𝓝 0) := by
  have hp : ContinuousWithinAt (fun t => ∫ u in Icc 0 t, Y u) (Icc 0 T) 0 :=
    (intervalIntegral.continuousOn_primitive_Icc hYi) 0 ⟨le_rfl, hT.le⟩
  have hb : ContinuousWithinAt
      (fun t => (1 + C * t) * (∫ u in Icc 0 t, Y u) + D * t ^ 2) (Icc 0 T) 0 :=
    (continuousWithinAt_const.add (continuousWithinAt_const.mul continuousWithinAt_id)).mul hp
      |>.add (continuousWithinAt_const.mul (continuousWithinAt_id.pow 2))
  have hb0 : Tendsto
      (fun t => (1 + C * t) * (∫ u in Icc 0 t, Y u) + D * t ^ 2)
      (𝓝[Icc 0 T] 0) (𝓝 0) := by simpa [ContinuousWithinAt] using hb
  apply squeeze_zero' _ _ hb0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg ht.1 (hY t ht)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rcases eq_or_lt_of_le ht.1 with hzero | hpos
    · simp [← hzero]
    · exact time_mul_energy_le_prefix_of_deriv_le ⟨hpos, ht.2⟩ hC hD hY hYc hYd hineq hYi

end YangMillsUniqueness
