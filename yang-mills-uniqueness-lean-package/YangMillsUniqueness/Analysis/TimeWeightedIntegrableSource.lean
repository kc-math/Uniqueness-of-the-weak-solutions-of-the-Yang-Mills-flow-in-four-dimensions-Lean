import YangMillsUniqueness.Analysis.WeightedDissipation

/-! Time-weighted energy and dissipation with a genuine integrable source.
The differential inequality remains an explicit scalar hypothesis, to be
proved for the actual geometric fields in a separate source realization. -/
namespace YangMillsUniqueness.TimeWeightedIntegrableSource
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

theorem energy_prefix {Y Y' D : ℝ → ℝ} {T t C : ℝ} (ht : t∈Ioc 0 T)
    (hC : 0≤C) (hD : ∀ u∈Icc 0 T,0≤D u)
    (hY : ∀ u∈Icc 0 T,0≤Y u) (hYc : ContinuousOn Y (Ioc 0 T))
    (hYd : ∀ u∈Ioo 0 T,HasDerivAt Y (Y' u) u)
    (hineq : ∀ u∈Ioo 0 T,Y' u≤C*Y u+D u)
    (hYi : IntegrableOn Y (Icc 0 T)) (hDi : IntegrableOn D (Icc 0 T)) :
    t*Y t≤(1+C*t)*(∫ u in Icc 0 t,Y u)+t*(∫ u in Icc 0 t,D u) := by
  have hi := time_mul_le_integral_add_source ht hYc hYd hineq
    (fun u hu => add_nonneg (mul_nonneg hC (hY u hu)) (hD u hu)) hYi ((hYi.const_mul C).add hDi)
  have hs : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc_right ht.2
  rw [integral_add ((hYi.mono_set hs).const_mul C) (hDi.mono_set hs),integral_const_mul] at hi
  nlinarith only [hi]

theorem energy_tendsto_zero {Y Y' D : ℝ → ℝ} {T C : ℝ} (hT : 0<T)
    (hC : 0≤C) (hD : ∀ u∈Icc 0 T,0≤D u)
    (hY : ∀ u∈Icc 0 T,0≤Y u) (hYc : ContinuousOn Y (Ioc 0 T))
    (hYd : ∀ u∈Ioo 0 T,HasDerivAt Y (Y' u) u)
    (hineq : ∀ u∈Ioo 0 T,Y' u≤C*Y u+D u)
    (hYi : IntegrableOn Y (Icc 0 T)) (hDi : IntegrableOn D (Icc 0 T)) :
    Tendsto (fun t => t*Y t) (𝓝[Icc 0 T] 0) (𝓝 0) := by
  have hpY : ContinuousWithinAt (fun t => ∫ u in Icc 0 t,Y u) (Icc 0 T) 0 :=
    (intervalIntegral.continuousOn_primitive_Icc hYi) 0 ⟨le_rfl,hT.le⟩
  have hpD : ContinuousWithinAt (fun t => ∫ u in Icc 0 t,D u) (Icc 0 T) 0 :=
    (intervalIntegral.continuousOn_primitive_Icc hDi) 0 ⟨le_rfl,hT.le⟩
  have hb : ContinuousWithinAt
      (fun t => (1+C*t)*(∫ u in Icc 0 t,Y u)+t*(∫ u in Icc 0 t,D u)) (Icc 0 T) 0 :=
    ((continuousWithinAt_const.add (continuousWithinAt_const.mul continuousWithinAt_id)).mul hpY).add
      (continuousWithinAt_id.mul hpD)
  have hb0 : Tendsto (fun t => (1+C*t)*(∫ u in Icc 0 t,Y u)+t*(∫ u in Icc 0 t,D u))
      (𝓝[Icc 0 T] 0) (𝓝 0) := by simpa [ContinuousWithinAt] using hb
  apply squeeze_zero' _ _ hb0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg ht.1 (hY t ht)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rcases eq_or_lt_of_le ht.1 with hz | hp
    · simp [←hz]
    · exact energy_prefix ⟨hp,ht.2⟩ hC hD hY hYc hYd hineq hYi hDi

theorem weighted_point_derivative_le {y y' z d C u t : ℝ}
    (hu : 0≤u) (hut : u≤t) (hC : 0≤C) (hy : 0≤y) (hd : 0≤d)
    (hineq : y'+z≤C*y+d) : y+u*y'≤(1+C*t)*y+t*d-u*z := by
  have hi := mul_le_mul_of_nonneg_left hineq hu
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hut hC) hy
  have he := mul_le_mul_of_nonneg_right hut hd
  nlinarith only [hi,hc,he]

theorem interval_weighted_compare {Y Y' S : ℝ → ℝ} {s t : ℝ} (hst : s≤t)
    (hYc : ContinuousOn Y (Icc s t))
    (hYd : ∀ u∈Ioo s t,HasDerivAt Y (Y' u) u)
    (hSi : IntegrableOn S (Icc s t))
    (hbound : ∀ u∈Ioo s t,Y u+u*Y' u≤S u) :
    t*Y t-s*Y s≤∫ u in s..t,S u := by
  apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hst
    (continuousOn_id.mul hYc)
    (fun u hu => ((hasDerivAt_id u).mul (hYd u hu)).hasDerivWithinAt) hSi
  intro u hu
  simpa only [id_eq,one_mul] using hbound u hu

theorem weighted_source_integrable {Y Z D : ℝ → ℝ} {s t C : ℝ}
    (hYi : IntegrableOn Y (Icc s t)) (hDi : IntegrableOn D (Icc s t))
    (hZi : IntegrableOn (fun u => u*Z u) (Icc s t)) :
    IntegrableOn (fun u => (1+C*t)*Y u+t*D u-u*Z u) (Icc s t) :=
  ((hYi.const_mul (1+C*t)).add (hDi.const_mul t)).sub hZi

theorem weighted_source_integral {Y Z D : ℝ → ℝ} {s t C : ℝ}
    (hYi : IntervalIntegrable Y volume s t) (hDi : IntervalIntegrable D volume s t)
    (hZi : IntervalIntegrable (fun u => u*Z u) volume s t) :
    (∫ u in s..t,(1+C*t)*Y u+t*D u-u*Z u)=
      (1+C*t)*(∫ u in s..t,Y u)+t*(∫ u in s..t,D u)-(∫ u in s..t,u*Z u) := by
  rw [intervalIntegral.integral_sub ((hYi.const_mul (1+C*t)).add (hDi.const_mul t)) hZi,
    intervalIntegral.integral_add (hYi.const_mul (1+C*t)) (hDi.const_mul t),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem nonnegative_interval_le_prefix {f : ℝ → ℝ} {T s t : ℝ}
    (hs : 0≤s) (hst : s≤t) (ht : t≤T) (hf : IntegrableOn f (Icc 0 T))
    (hn : ∀ u∈Icc 0 T,0≤f u) : (∫ u in s..t,f u)≤∫ u in Icc 0 t,f u := by
  rw [intervalIntegral.integral_of_le hst,←integral_Icc_eq_integral_Ioc]
  apply setIntegral_mono_set (hf.mono_set (Icc_subset_Icc_right ht))
  · exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall
      (fun u hu => hn u ⟨hu.1,hu.2.trans ht⟩))
  · exact Eventually.of_forall (fun u hu => ⟨hs.trans hu.1,hu.2⟩)

theorem dissipation_away_zero {Y Y' Z D : ℝ → ℝ} {T s t C : ℝ}
    (hs : 0<s) (hst : s≤t) (ht : t≤T)
    (hC : 0≤C) (hD : ∀ u∈Icc 0 T,0≤D u)
    (hY : ∀ u∈Icc 0 T,0≤Y u) (hYc : ContinuousOn Y (Ioc 0 T))
    (hZc : ContinuousOn Z (Ioc 0 T))
    (hYd : ∀ u∈Ioo 0 T,HasDerivAt Y (Y' u) u)
    (hineq : ∀ u∈Ioo 0 T,Y' u+Z u≤C*Y u+D u)
    (hYi : IntegrableOn Y (Icc 0 T)) (hDi : IntegrableOn D (Icc 0 T)) :
    t*Y t+(∫ u in s..t,u*Z u)≤s*Y s+
      (1+C*t)*(∫ u in Icc 0 t,Y u)+t*(∫ u in Icc 0 t,D u) := by
  have hsub : Icc s t⊆Ioc 0 T := fun u hu => ⟨hs.trans_le hu.1,hu.2.trans ht⟩
  have hsubcc : Icc s t⊆Icc 0 T := fun u hu => ⟨(hsub hu).1.le,(hsub hu).2⟩
  have hYis := hYi.mono_set hsubcc
  have hDis := hDi.mono_set hsubcc
  have hZis : IntegrableOn (fun u => u*Z u) (Icc s t) :=
    (continuousOn_id.mul (hZc.mono hsub)).integrableOn_Icc
  have hsrc := weighted_source_integrable (C := C) hYis hDis hZis
  have hb := interval_weighted_compare hst (hYc.mono hsub)
    (fun u hu => hYd u ⟨hs.trans hu.1,hu.2.trans_le ht⟩) hsrc (fun u hu => by
      have huT : u∈Ioo 0 T := ⟨hs.trans hu.1,hu.2.trans_le ht⟩
      exact weighted_point_derivative_le huT.1.le hu.2.le hC
        (hY u ⟨huT.1.le,huT.2.le⟩) (hD u ⟨huT.1.le,huT.2.le⟩) (hineq u huT))
  have hYint : IntervalIntegrable Y volume s t := by
    rwa [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
  have hDint : IntervalIntegrable D volume s t := by
    rwa [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
  have hZint : IntervalIntegrable (fun u => u*Z u) volume s t := by
    rwa [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
  have hb' := hb.trans_eq (weighted_source_integral (C := C) hYint hDint hZint)
  have ht0 : 0≤t := hs.le.trans hst
  have hfactor : 0≤1+C*t := by positivity
  have hpreY := mul_le_mul_of_nonneg_left (nonnegative_interval_le_prefix hs.le hst ht hYi hY) hfactor
  have hpreD := mul_le_mul_of_nonneg_left (nonnegative_interval_le_prefix hs.le hst ht hDi hD) ht0
  linarith only [hb',hpreY,hpreD]

theorem dissipation_integrable_and_bound
    {Y Y' Z D : ℝ → ℝ} {T C : ℝ} (hT : 0 < T)
    (hC : 0 ≤ C) (hD : ∀ u∈Icc 0 T,0≤D u)
    (hY : ∀ u ∈ Icc 0 T, 0 ≤ Y u)
    (hZ : ∀ u ∈ Icc 0 T, 0 ≤ Z u)
    (hYc : ContinuousOn Y (Ioc 0 T))
    (hZc : ContinuousOn Z (Ioc 0 T))
    (hYd : ∀ u ∈ Ioo 0 T, HasDerivAt Y (Y' u) u)
    (hineq : ∀ u ∈ Ioo 0 T, Y' u + Z u ≤ C * Y u + D u)
    (hYi : IntegrableOn Y (Icc 0 T)) (hDi : IntegrableOn D (Icc 0 T)) :
    IntegrableOn (fun u => u * Z u) (Icc 0 T) ∧
      T * Y T + (∫ u in Icc 0 T, u * Z u) ≤
        (1 + C * T) * (∫ u in Icc 0 T, Y u) + T * (∫ u in Icc 0 T,D u) := by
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
  have hYupper (u : ℝ) (hu : u ∈ Ioo 0 T) : Y' u ≤ C * Y u + D u := by
    have hz := hZ u ⟨hu.1.le, hu.2.le⟩
    have hi := hineq u hu
    linarith
  have hYa_lim : Tendsto (fun n => a n * Y (a n)) atTop (𝓝 0) :=
    (energy_tendsto_zero hT hC hD hY hYc hYd hYupper hYi hDi).comp ha_within
  let M := (1 + C * T) * (∫ u in Icc 0 T, Y u) + T * (∫ u in Icc 0 T,D u)
  have hbound (n : ℕ) : T * Y T + (∫ u in a n..T, u * Z u) ≤ a n * Y (a n) + M := by
    simpa only [M, add_assoc] using
      dissipation_away_zero (ha_pos n) (ha_le n) le_rfl
        hC hD hY hYc hZc hYd hineq hYi hDi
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



theorem energy_dissipation_prefix
    {Y Y' Z D : ℝ → ℝ} {T t C : ℝ} (ht : t ∈ Ioc 0 T)
    (hC : 0 ≤ C) (hD : ∀ u∈Icc 0 T,0≤D u)
    (hY : ∀ u ∈ Icc 0 T, 0 ≤ Y u)
    (hZ : ∀ u ∈ Icc 0 T, 0 ≤ Z u)
    (hYc : ContinuousOn Y (Ioc 0 T))
    (hZc : ContinuousOn Z (Ioc 0 T))
    (hYd : ∀ u ∈ Ioo 0 T, HasDerivAt Y (Y' u) u)
    (hineq : ∀ u ∈ Ioo 0 T, Y' u + Z u ≤ C * Y u + D u)
    (hYi : IntegrableOn Y (Icc 0 T)) (hDi : IntegrableOn D (Icc 0 T)) :
    t * Y t + (∫ u in Icc 0 t, u * Z u) ≤
      (1 + C * t) * (∫ u in Icc 0 t, Y u) + t * (∫ u in Icc 0 t,D u) := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hsuboc : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hsuboo : Ioo (0 : ℝ) t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  exact (dissipation_integrable_and_bound ht.1 hC (fun u hu => hD u (hsub hu))
    (fun u hu => hY u (hsub hu)) (fun u hu => hZ u (hsub hu))
    (hYc.mono hsuboc) (hZc.mono hsuboc) (fun u hu => hYd u (hsuboo hu))
    (fun u hu => hineq u (hsuboo hu)) (hYi.mono_set hsub) (hDi.mono_set hsub)).2


theorem energy_dissipation_tendsto_zero
    {Y Y' Z D : ℝ → ℝ} {T C : ℝ} (hT : 0 < T)
    (hC : 0 ≤ C) (hD : ∀ u∈Icc 0 T,0≤D u)
    (hY : ∀ u ∈ Icc 0 T, 0 ≤ Y u)
    (hZ : ∀ u ∈ Icc 0 T, 0 ≤ Z u)
    (hYc : ContinuousOn Y (Ioc 0 T))
    (hZc : ContinuousOn Z (Ioc 0 T))
    (hYd : ∀ u ∈ Ioo 0 T, HasDerivAt Y (Y' u) u)
    (hineq : ∀ u ∈ Ioo 0 T, Y' u + Z u ≤ C * Y u + D u)
    (hYi : IntegrableOn Y (Icc 0 T)) (hDi : IntegrableOn D (Icc 0 T)) :
    Tendsto (fun t => t * Y t + ∫ u in Icc 0 t, u * Z u)
      (𝓝[Icc 0 T] 0) (𝓝 0) := by
  have hYupper (u : ℝ) (hu : u ∈ Ioo 0 T) : Y' u ≤ C * Y u + D u := by
    have hz := hZ u ⟨hu.1.le, hu.2.le⟩
    have hi := hineq u hu
    linarith
  have hYlim := energy_tendsto_zero hT hC hD hY hYc hYd hYupper hYi hDi
  have hZi := (dissipation_integrable_and_bound hT hC hD hY hZ
    hYc hZc hYd hineq hYi hDi).1
  have hprim : ContinuousWithinAt (fun t => ∫ u in Icc 0 t, u * Z u) (Icc 0 T) 0 :=
    (intervalIntegral.continuousOn_primitive_Icc hZi) 0 ⟨le_rfl, hT.le⟩
  have hZlim : Tendsto (fun t => ∫ u in Icc 0 t, u * Z u) (𝓝[Icc 0 T] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt] using hprim
  simpa only [add_zero] using hYlim.add hZlim

end
end YangMillsUniqueness.TimeWeightedIntegrableSource
