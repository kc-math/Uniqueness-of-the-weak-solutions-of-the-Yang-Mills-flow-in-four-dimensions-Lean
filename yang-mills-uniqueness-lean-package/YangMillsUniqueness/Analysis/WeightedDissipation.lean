import YangMillsUniqueness.Analysis.TimeWeightedEnergy
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Time-weighted dissipation from the differential energy inequality

The integrability of `t * Z t` is derived, not assumed. On positive-time
subintervals the proof integrates the derivative of `t * Y t`. It then uses
the proved vanishing initial weighted-energy trace and the positive improper
integral criterion to remove the initial endpoint. The geometric evolution
identity and its scalar differential inequality remain separate inputs.
-/

open Set MeasureTheory Filter
open scoped Topology

set_option maxHeartbeats 600000

namespace YangMillsUniqueness

/-- The positive-time weighted estimate, before removing the initial endpoint.
No integrability of the derivative `Y'` is assumed. -/
theorem weighted_dissipation_bound_away_zero
    {Y Y' Z : ℝ → ℝ} {T s t C D : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ T)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hY : ∀ u ∈ Icc 0 T, 0 ≤ Y u)
    (hYc : ContinuousOn Y (Ioc 0 T))
    (hZc : ContinuousOn Z (Ioc 0 T))
    (hYd : ∀ u ∈ Ioo 0 T, HasDerivAt Y (Y' u) u)
    (hineq : ∀ u ∈ Ioo 0 T, Y' u + Z u ≤ C * Y u + D)
    (hYi : IntegrableOn Y (Icc 0 T)) :
    t * Y t + (∫ u in s..t, u * Z u) ≤
      s * Y s + (1 + C * t) * (∫ u in Icc 0 t, Y u) + D * t ^ 2 := by
  have hsub : Icc s t ⊆ Ioc 0 T := fun u hu => ⟨hs.trans_le hu.1, hu.2.trans ht⟩
  have hsubcc : Icc s t ⊆ Icc 0 T := fun u hu => ⟨(hsub hu).1.le, (hsub hu).2⟩
  have hYis : IntegrableOn Y (Icc s t) := hYi.mono_set hsubcc
  have hZis : IntegrableOn (fun u => u * Z u) (Icc s t) :=
    (continuousOn_id.mul (hZc.mono hsub)).integrableOn_Icc
  have hsrc : IntegrableOn
      (fun u => (1 + C * t) * Y u + D * t - u * Z u) (Icc s t) :=
    ((hYis.const_mul (1 + C * t)).add
      (integrableOn_const measure_Icc_lt_top.ne)).sub hZis
  have hbound := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hst
    (continuousOn_id.mul (hYc.mono hsub))
    (fun u hu => ((hasDerivAt_id u).mul
      (hYd u ⟨hs.trans hu.1, hu.2.trans_le ht⟩)).hasDerivWithinAt)
    hsrc (fun u hu => by
      have huT : u ∈ Ioo 0 T := ⟨hs.trans hu.1, hu.2.trans_le ht⟩
      have hy := hY u ⟨huT.1.le, huT.2.le⟩
      have hi := hineq u huT
      have hmul := mul_le_mul_of_nonneg_left hi huT.1.le
      have hc := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu.2.le hC) hy
      have hd := mul_le_mul_of_nonneg_left hu.2.le hD
      simp only [id_eq, one_mul]
      nlinarith)
  have hYint : IntervalIntegrable Y volume s t := by
    rwa [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
  have hZint : IntervalIntegrable (fun u => u * Z u) volume s t := by
    rwa [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
  rw [intervalIntegral.integral_sub
      ((hYint.const_mul (1 + C * t)).add intervalIntegrable_const) hZint,
    intervalIntegral.integral_add (hYint.const_mul (1 + C * t)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hbound
  have hpre : (∫ u in s..t, Y u) ≤ ∫ u in Icc 0 t, Y u := by
    rw [intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_mono_set (hYi.mono_set (Icc_subset_Icc_right ht))
    · exact (ae_restrict_iff' measurableSet_Icc).2
        (Eventually.of_forall fun u hu => hY u ⟨hu.1, hu.2.trans ht⟩)
    · exact Eventually.of_forall fun u hu => ⟨hs.le.trans hu.1, hu.2⟩
  have hfactor : 0 ≤ 1 + C * t := by
    have : 0 ≤ t := hs.le.trans hst
    positivity
  have hpre' := mul_le_mul_of_nonneg_left hpre hfactor
  have hds : 0 ≤ D * t * s := by
    have : 0 ≤ t := hs.le.trans hst
    positivity
  simp only [Pi.mul_apply, id_eq, smul_eq_mul] at hbound
  nlinarith


/-- The time-weighted dissipation is integrable, with the energy estimate up to
zero. Only `Y` is assumed integrable; the integrability of `u * Z u` follows
from the differential inequality and positivity of the dissipation. -/
theorem weighted_dissipation_integrable_and_bound
    {Y Y' Z : ℝ → ℝ} {T C D : ℝ} (hT : 0 < T)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hY : ∀ u ∈ Icc 0 T, 0 ≤ Y u)
    (hZ : ∀ u ∈ Icc 0 T, 0 ≤ Z u)
    (hYc : ContinuousOn Y (Ioc 0 T))
    (hZc : ContinuousOn Z (Ioc 0 T))
    (hYd : ∀ u ∈ Ioo 0 T, HasDerivAt Y (Y' u) u)
    (hineq : ∀ u ∈ Ioo 0 T, Y' u + Z u ≤ C * Y u + D)
    (hYi : IntegrableOn Y (Icc 0 T)) :
    IntegrableOn (fun u => u * Z u) (Icc 0 T) ∧
      T * Y T + (∫ u in Icc 0 T, u * Z u) ≤
        (1 + C * T) * (∫ u in Icc 0 T, Y u) + D * T ^ 2 := by
  let a : ℕ → ℝ := fun n => T / ((n : ℝ) + 1)
  have ha_pos (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have ha_le (n : ℕ) : a n ≤ T := by
    dsimp [a]
    exact div_le_self hT.le (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have ha_mem (n : ℕ) : a n ∈ Icc 0 T := ⟨(ha_pos n).le, ha_le n⟩
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    simpa [a, div_eq_mul_inv] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul T
  have ha_within : Tendsto a atTop (𝓝[Icc 0 T] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha_lim, Eventually.of_forall ha_mem⟩
  have hYupper (u : ℝ) (hu : u ∈ Ioo 0 T) : Y' u ≤ C * Y u + D := by
    have hz := hZ u ⟨hu.1.le, hu.2.le⟩
    have hi := hineq u hu
    linarith
  have hYa_lim : Tendsto (fun n => a n * Y (a n)) atTop (𝓝 0) :=
    (time_mul_energy_tendsto_zero hT hC hD hY hYc hYd hYupper hYi).comp ha_within
  let M := (1 + C * T) * (∫ u in Icc 0 T, Y u) + D * T ^ 2
  have hbound (n : ℕ) : T * Y T + (∫ u in a n..T, u * Z u) ≤ a n * Y (a n) + M := by
    simpa only [M, add_assoc] using
      weighted_dissipation_bound_away_zero (ha_pos n) (ha_le n) le_rfl
        hC hD hY hYc hZc hYd hineq hYi
  have hlocal (n : ℕ) : IntegrableOn (fun u => u * Z u) (Ioc (a n) T) :=
    ((continuousOn_id.mul (hZc.mono (fun u hu =>
      ⟨(ha_pos n).trans_le hu.1, hu.2⟩))).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hnorm (n : ℕ) : (∫ u in Ioc (a n) T, ‖u * Z u‖) = ∫ u in a n..T, u * Z u := by
    rw [intervalIntegral.integral_of_le (ha_le n)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    exact Real.norm_of_nonneg (mul_nonneg ((ha_pos n).trans hu.1).le
      (hZ u ⟨((ha_pos n).trans hu.1).le, hu.2⟩))
  have hnormBound : ∀ᶠ n in atTop, (∫ u in Ioc (a n) T, ‖u * Z u‖) ≤ 1 + M := by
    filter_upwards [hYa_lim.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with n hn
    rw [hnorm n]
    have hi := hbound n
    have htY : 0 ≤ T * Y T := mul_nonneg hT.le (hY T ⟨hT.le, le_rfl⟩)
    linarith
  have hZi_oc : IntegrableOn (fun u => u * Z u) (Ioc 0 T) :=
    integrableOn_Ioc_of_intervalIntegral_norm_bounded_left hlocal ha_lim hnormBound
  have hZi : IntegrableOn (fun u => u * Z u) (Icc 0 T) :=
    by rwa [integrableOn_Icc_iff_integrableOn_Ioc]
  refine ⟨hZi, ?_⟩
  have hprim : ContinuousOn (fun s => ∫ u in s..T, u * Z u) (Icc 0 T) := by
    rw [← uIcc_of_le hT.le] at hZi ⊢
    exact intervalIntegral.continuousOn_primitive_interval_left hZi
  have hprim_lim : Tendsto (fun n => ∫ u in a n..T, u * Z u) atTop
      (𝓝 (∫ u in 0..T, u * Z u)) :=
    (hprim 0 ⟨le_rfl, hT.le⟩).tendsto.comp ha_within
  have hfinal := le_of_tendsto_of_tendsto
    (tendsto_const_nhds.add hprim_lim) (hYa_lim.add_const M) (Eventually.of_forall hbound)
  simpa only [zero_add, intervalIntegral.integral_of_le hT.le,
    ← integral_Icc_eq_integral_Ioc, M] using hfinal


/-- The time-weighted estimate on every positive prefix. The source term is
bounded by the coarse, sufficient quantity `D * t²`. -/
theorem time_weighted_energy_dissipation_le_prefix
    {Y Y' Z : ℝ → ℝ} {T t C D : ℝ} (ht : t ∈ Ioc 0 T)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hY : ∀ u ∈ Icc 0 T, 0 ≤ Y u)
    (hZ : ∀ u ∈ Icc 0 T, 0 ≤ Z u)
    (hYc : ContinuousOn Y (Ioc 0 T))
    (hZc : ContinuousOn Z (Ioc 0 T))
    (hYd : ∀ u ∈ Ioo 0 T, HasDerivAt Y (Y' u) u)
    (hineq : ∀ u ∈ Ioo 0 T, Y' u + Z u ≤ C * Y u + D)
    (hYi : IntegrableOn Y (Icc 0 T)) :
    t * Y t + (∫ u in Icc 0 t, u * Z u) ≤
      (1 + C * t) * (∫ u in Icc 0 t, Y u) + D * t ^ 2 := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hsuboc : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hsuboo : Ioo (0 : ℝ) t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  exact (weighted_dissipation_integrable_and_bound ht.1 hC hD
    (fun u hu => hY u (hsub hu)) (fun u hu => hZ u (hsub hu))
    (hYc.mono hsuboc) (hZc.mono hsuboc) (fun u hu => hYd u (hsuboo hu))
    (fun u hu => hineq u (hsuboo hu)) (hYi.mono_set hsub)).2

/-- Both the weighted energy and accumulated weighted dissipation vanish at
the initial time. In particular this conclusion does not assume a finite
unweighted dissipation integral. -/
theorem time_weighted_energy_dissipation_tendsto_zero
    {Y Y' Z : ℝ → ℝ} {T C D : ℝ} (hT : 0 < T)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hY : ∀ u ∈ Icc 0 T, 0 ≤ Y u)
    (hZ : ∀ u ∈ Icc 0 T, 0 ≤ Z u)
    (hYc : ContinuousOn Y (Ioc 0 T))
    (hZc : ContinuousOn Z (Ioc 0 T))
    (hYd : ∀ u ∈ Ioo 0 T, HasDerivAt Y (Y' u) u)
    (hineq : ∀ u ∈ Ioo 0 T, Y' u + Z u ≤ C * Y u + D)
    (hYi : IntegrableOn Y (Icc 0 T)) :
    Tendsto (fun t => t * Y t + ∫ u in Icc 0 t, u * Z u)
      (𝓝[Icc 0 T] 0) (𝓝 0) := by
  have hYupper (u : ℝ) (hu : u ∈ Ioo 0 T) : Y' u ≤ C * Y u + D := by
    have hz := hZ u ⟨hu.1.le, hu.2.le⟩
    have hi := hineq u hu
    linarith
  have hYlim := time_mul_energy_tendsto_zero hT hC hD hY hYc hYd hYupper hYi
  have hZi := (weighted_dissipation_integrable_and_bound hT hC hD hY hZ
    hYc hZc hYd hineq hYi).1
  have hprim : ContinuousWithinAt (fun t => ∫ u in Icc 0 t, u * Z u) (Icc 0 T) 0 :=
    (intervalIntegral.continuousOn_primitive_Icc hZi) 0 ⟨le_rfl, hT.le⟩
  have hZlim : Tendsto (fun t => ∫ u in Icc 0 t, u * Z u) (𝓝[Icc 0 T] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt] using hprim
  simpa only [add_zero] using hYlim.add hZlim

end YangMillsUniqueness
