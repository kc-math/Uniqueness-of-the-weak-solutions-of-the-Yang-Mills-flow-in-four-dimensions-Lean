import YangMillsUniqueness.Analysis.IntegralUniqueness
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Homogeneous integral uniqueness with a genuinely L1 coefficient on
the whole time interval. Only the scalar primitive is continued; no PDE
solution, gauge or positive-time spatial regularity is restarted. -/
namespace YangMillsUniqueness.CausalIntegralUniqueness
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

private theorem supported_interval {T a b : ℝ} (f : ℝ→ℝ)
    (ha : 0≤a) (hab : a≤b) (hb : b≤T) :
    (∫ s in a..b,(Icc 0 T).indicator f s)=∫ s in Icc a b,f s := by
  rw [intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hsT : s∈Icc 0 T := ⟨ha.trans hs.1,hs.2.trans hb⟩
  exact indicator_of_mem hsT f

/-- A continuous nonnegative energy dominated by its own causal integral
vanishes on the WHOLE interval for any nonnegative integrable coefficient.
There is no small-total-mass or physical restart hypothesis. -/
theorem eq_zero_of_prefix {T : ℝ} (hT : 0≤T) {E h : ℝ→ℝ}
    (hEc : ContinuousOn E (Icc 0 T))
    (hEn : ∀ t∈Icc 0 T,0≤E t) (hhn : ∀ t∈Icc 0 T,0≤h t)
    (hhi : IntegrableOn h (Icc 0 T) volume)
    (hbound : ∀ t∈Icc 0 T,E t≤∫ s in Icc 0 t,h s*E s) :
    ∀ t∈Icc 0 T,E t=0 := by
  classical
  have hEi : IntegrableOn (fun t=>h t*E t) (Icc 0 T) volume :=
    hhi.mul_continuousOn hEc isCompact_Icc
  let g : ℝ→ℝ := (Icc 0 T).indicator (fun t=>h t*E t)
  let k : ℝ→ℝ := (Icc 0 T).indicator h
  have hgi : Integrable g volume := hEi.integrable_indicator measurableSet_Icc
  have hki : Integrable k volume := hhi.integrable_indicator measurableSet_Icc
  let F : ℝ→ℝ := fun t=>∫ s in 0..t,g s
  have hFc : Continuous F := intervalIntegral.continuous_primitive
    (fun _ _=>hgi.intervalIntegrable) 0
  let S : Set ℝ := Icc 0 T∩F ⁻¹' {0}
  have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hFc)
  have hS0 : 0∈S := ⟨⟨le_rfl,hT⟩,by simp [F]⟩
  obtain ⟨a,ha,hamax⟩ := hSc.exists_isMaxOn ⟨0,hS0⟩ continuous_id.continuousOn
  have ha0 : 0≤a := ha.1.1
  have haT : a≤T := ha.1.2
  have hFa : F a=0 := ha.2
  have haeq : a=T := by
    by_contra hne
    have haLT : a<T := lt_of_le_of_ne haT hne
    let K : ℝ→ℝ := fun b=>∫ s in a..b,k s
    have hKc : Continuous K := intervalIntegral.continuous_primitive
      (fun _ _=>hki.intervalIntegrable) a
    obtain ⟨δ,hδ,hδK⟩ := Metric.continuousAt_iff.mp hKc.continuousAt 1 (by norm_num)
    let e : ℝ := min (δ/2) ((T-a)/2)
    have he : 0<e := lt_min (half_pos hδ) (half_pos (sub_pos.mpr haLT))
    let b : ℝ := a+e
    have hab : a<b := by dsimp [b];linarith
    have hbT : b≤T := by
      have heT : e≤(T-a)/2 := min_le_right _ _
      dsimp [b]
      linarith
    have hba : dist b a<δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hab.le)]
      have heδ : e≤δ/2 := min_le_left _ _
      dsimp [b]
      linarith
    have hKsmall : |K b|<1 := by
      have h := hδK hba
      simpa [Real.dist_eq,K] using h
    have hsmall : (∫ s in Icc a b,h s)<1 := by
      have heq : K b=∫ s in Icc a b,h s := supported_interval h ha0 hab.le hbT
      exact heq ▸ (abs_lt.mp hKsmall).2
    have hsub : Icc a b⊆Icc 0 T := Icc_subset_Icc ha0 hbT
    have htail : ∀ t∈Icc a b,E t≤∫ s in Icc a b,h s*E s := by
      intro t ht
      have htT := hsub ht
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hgi.intervalIntegrable : IntervalIntegrable g volume 0 a)
        (hgi.intervalIntegrable : IntervalIntegrable g volume a t)
      change F a+(∫ s in a..t,g s)=F t at hsplit
      rw [hFa,zero_add] at hsplit
      calc
        E t≤∫ s in Icc 0 t,h s*E s := hbound t htT
        _=F t := (supported_interval (fun s=>h s*E s) le_rfl htT.1 htT.2).symm
        _=∫ s in a..t,g s := hsplit.symm
        _=∫ s in Icc a t,h s*E s := supported_interval (fun s=>h s*E s) ha0 ht.1 htT.2
        _≤∫ s in Icc a b,h s*E s := by
          apply setIntegral_mono_set (hEi.mono_set hsub)
          · exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun s hs=>
              mul_nonneg (hhn s (hsub hs)) (hEn s (hsub hs)))
          · exact Eventually.of_forall fun s hs=>⟨hs.1,hs.2.trans ht.2⟩
    have hzero : ∀ t∈Icc a b,E t=0 :=
      eq_zero_of_integral_contraction isCompact_Icc measurableSet_Icc (hEc.mono hsub)
        (fun t ht=>hEn t (hsub ht)) (fun t ht=>hhn t (hsub ht))
        (hhi.mono_set hsub) (hEi.mono_set hsub) (by norm_num : (0 : ℝ)≤1)
        (by simpa only [one_mul] using hsmall)
        (by simpa only [one_mul] using htail)
    have hzint : (∫ s in Icc a b,h s*E s)=0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      simp only [hzero s hs,mul_zero,Pi.zero_apply]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hgi.intervalIntegrable : IntervalIntegrable g volume 0 a)
      (hgi.intervalIntegrable : IntervalIntegrable g volume a b)
    change F a+(∫ s in a..b,g s)=F b at hsplit
    have htailzero : (∫ s in a..b,g s)=0 :=
      (supported_interval (fun s=>h s*E s) ha0 hab.le hbT).trans hzint
    have hFb : F b=0 := by rw [←hsplit,hFa,htailzero,zero_add]
    have hbS : b∈S := ⟨⟨ha0.trans hab.le,hbT⟩,hFb⟩
    have hmax : b≤a := hamax hbS
    exact (not_le.mpr hab) hmax
  have htotal : (∫ s in Icc 0 T,h s*E s)=0 := by
    have heq : F T=∫ s in Icc 0 T,h s*E s :=
      supported_interval (fun s=>h s*E s) le_rfl hT le_rfl
    rw [←heq,←haeq]
    exact hFa
  intro t ht
  apply le_antisymm _ (hEn t ht)
  exact (hbound t ht).trans ((prefix_integral_le ht hEi
    (fun s hs=>mul_nonneg (hhn s hs) (hEn s hs))).trans_eq htotal)

/-- The two actual comparison inequalities may be combined with a free
Young parameter AFTER their geometric leading constant is fixed. This
scalar theorem requires both inequalities honestly; it supplies neither
geometric estimate nor any original-class or gauge realization. -/
theorem eq_zero_of_coupled_prefix {T K α : ℝ} (hT : 0≤T) (hK : 1≤K)
    (hKα : K*α≤1/2) {E H D Y₀ Y₁ Z₀ Z₁ : ℝ→ℝ}
    (hEc : ContinuousOn E (Icc 0 T)) (hHc : ContinuousOn H (Icc 0 T))
    (hEn : ∀ t∈Icc 0 T,0≤E t) (hHn : ∀ t∈Icc 0 T,0≤H t)
    (hY₀n : ∀ t∈Icc 0 T,0≤Y₀ t) (hY₁n : ∀ t∈Icc 0 T,0≤Y₁ t)
    (hZ₀n : ∀ t∈Icc 0 T,0≤Z₀ t) (hZ₁n : ∀ t∈Icc 0 T,0≤Z₁ t)
    (hY₀i : IntegrableOn Y₀ (Icc 0 T) volume)
    (hY₁i : IntegrableOn Y₁ (Icc 0 T) volume)
    (hZ₀i : IntegrableOn Z₀ (Icc 0 T) volume) (hZ₁i : IntegrableOn Z₁ (Icc 0 T) volume)
    (hfirst : ∀ t∈Icc 0 T,E t+(∫ s in Icc 0 t,D s)≤
      α*H t+(∫ s in Icc 0 t,Y₀ s*E s)+∫ s in Icc 0 t,Z₀ s*H s)
    (hsecond : ∀ t∈Icc 0 T,H t≤K*(∫ s in Icc 0 t,D s)+
      (∫ s in Icc 0 t,Y₁ s*E s)+∫ s in Icc 0 t,Z₁ s*H s) :
    (∀ t∈Icc 0 T,E t=0)∧∀ t∈Icc 0 T,H t=0 := by
  have hKn : 0≤K := le_trans (by norm_num) hK
  let W : ℝ→ℝ := fun t=>K*E t+(1/2)*H t
  let Y : ℝ→ℝ := fun t=>K*Y₀ t+Y₁ t+2*(K*Z₀ t+Z₁ t)
  have hWc : ContinuousOn W (Icc 0 T) :=
    (continuousOn_const.mul hEc).add (continuousOn_const.mul hHc)
  have hWn : ∀ t∈Icc 0 T,0≤W t := fun t ht=>
    add_nonneg (mul_nonneg hKn (hEn t ht)) (mul_nonneg (by norm_num) (hHn t ht))
  have hYn : ∀ t∈Icc 0 T,0≤Y t := fun t ht=>
    add_nonneg (add_nonneg (mul_nonneg hKn (hY₀n t ht)) (hY₁n t ht))
      (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hKn (hZ₀n t ht)) (hZ₁n t ht)))
  have hYi : IntegrableOn Y (Icc 0 T) volume :=
    ((hY₀i.const_mul K).add hY₁i).add (((hZ₀i.const_mul K).add hZ₁i).const_mul 2)
  have hEi₀ := hY₀i.mul_continuousOn hEc isCompact_Icc
  have hEi₁ := hY₁i.mul_continuousOn hEc isCompact_Icc
  have hHi₀ := hZ₀i.mul_continuousOn hHc isCompact_Icc
  have hHi₁ := hZ₁i.mul_continuousOn hHc isCompact_Icc
  have hWi := hYi.mul_continuousOn hWc isCompact_Icc
  have hEW : ∀ t∈Icc 0 T,E t≤W t := by
    intro t ht
    have hKE := mul_nonneg (sub_nonneg.mpr hK) (hEn t ht)
    dsimp only [W]
    nlinarith only [hKE,hHn t ht]
  have hHW : ∀ t∈Icc 0 T,H t≤2*W t := by
    intro t ht
    have hKE := mul_nonneg hKn (hEn t ht)
    dsimp only [W]
    nlinarith only [hKE]
  have hWbound : ∀ t∈Icc 0 T,W t≤∫ s in Icc 0 t,Y s*W s := by
    intro t ht
    have hfirstK := mul_le_mul_of_nonneg_left (hfirst t ht) hKn
    have hαH := mul_le_mul_of_nonneg_right hKα (hHn t ht)
    have hsum : W t≤K*(∫ s in Icc 0 t,Y₀ s*E s)+
        (∫ s in Icc 0 t,Y₁ s*E s)+K*(∫ s in Icc 0 t,Z₀ s*H s)+
        ∫ s in Icc 0 t,Z₁ s*H s := by
      dsimp only [W]
      nlinarith only [hfirstK,hsecond t ht,hαH]
    have hsub : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc_right ht.2
    have hi₀ := hEi₀.mono_set hsub
    have hi₁ := hEi₁.mono_set hsub
    have hiH₀ := hHi₀.mono_set hsub
    have hiH₁ := hHi₁.mono_set hsub
    have heq : K*(∫ s in Icc 0 t,Y₀ s*E s)+(∫ s in Icc 0 t,Y₁ s*E s)+
        K*(∫ s in Icc 0 t,Z₀ s*H s)+(∫ s in Icc 0 t,Z₁ s*H s)=
        ∫ s in Icc 0 t,((K*(Y₀ s*E s)+Y₁ s*E s)+K*(Z₀ s*H s))+Z₁ s*H s := by
      have hAdd₃ := integral_add (((hi₀.const_mul K).add hi₁).add (hiH₀.const_mul K)) hiH₁
      have hAdd₂ := integral_add ((hi₀.const_mul K).add hi₁) (hiH₀.const_mul K)
      have hAdd₁ := integral_add (hi₀.const_mul K) hi₁
      simp only [Pi.add_apply] at hAdd₃ hAdd₂ hAdd₁
      rw [hAdd₃,hAdd₂,hAdd₁]
      simp only [integral_const_mul]
    apply hsum.trans (heq.le.trans _)
    apply integral_mono_ae ((((hi₀.const_mul K).add hi₁).add (hiH₀.const_mul K)).add hiH₁) (hWi.mono_set hsub)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hsT := hsub hs
    have h₀ := mul_le_mul_of_nonneg_left (hEW s hsT) (mul_nonneg hKn (hY₀n s hsT))
    have h₁ := mul_le_mul_of_nonneg_left (hEW s hsT) (hY₁n s hsT)
    have hZ₀ := mul_le_mul_of_nonneg_left (hHW s hsT) (mul_nonneg hKn (hZ₀n s hsT))
    have hZ₁ := mul_le_mul_of_nonneg_left (hHW s hsT) (hZ₁n s hsT)
    simp only [Pi.add_apply]
    dsimp only [Y]
    nlinarith only [h₀,h₁,hZ₀,hZ₁]
  have hWzero := eq_zero_of_prefix hT hWc hWn hYn hYi hWbound
  constructor
  · intro t ht
    exact le_antisymm ((hEW t ht).trans_eq (hWzero t ht)) (hEn t ht)
  · intro t ht
    apply le_antisymm _ (hHn t ht)
    simpa only [hWzero t ht,mul_zero] using hHW t ht

end
end YangMillsUniqueness.CausalIntegralUniqueness
