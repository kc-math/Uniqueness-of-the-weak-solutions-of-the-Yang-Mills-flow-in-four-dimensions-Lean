import YangMillsUniqueness.Analysis.PrimitiveWeakDerivative

/-!
# Bilinear chain rule for actual Bochner primitives

Fubini on the time triangle proves the product rule for an arbitrary
bounded bilinear map, including noncommutative matrix multiplication.
Only integrability of the two velocities and their literal primitives
is used. No classical derivative or product primitive is assumed.
-/

namespace YangMillsUniqueness.BilinearPrimitiveChain
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

variable {E F H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  (B : E →L[ℝ] F →L[ℝ] H)

omit [CompleteSpace F] in
theorem integral_left {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → E} (hf : Integrable f μ) (w : F) :
    (∫ x,B (f x) w ∂μ)=B (∫ x,f x ∂μ) w :=
  (B.flip w).integral_comp_comm hf

omit [CompleteSpace E] in
theorem integral_right {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → F} (hf : Integrable f μ) (w : E) :
    (∫ x,B w (f x) ∂μ)=B w (∫ x,f x ∂μ) :=
  (B w).integral_comp_comm hf

theorem integral_primitive {a b : ℝ} {v : ℝ → E} {w : ℝ → F}
    (hv : IntegrableOn v (Icc a b)) (hw : IntegrableOn w (Icc a b)) :
    (∫ t in Icc a b, B (∫ s in a..t,v s) (w t))=
      ∫ s in Icc a b, B (v s) (∫ t in s..b,w t) := by
  let k : ℝ → ℝ → H := fun s t => if s≤t then B (v s) (w t) else 0
  have hprod : Integrable (fun p : ℝ × ℝ => B (v p.1) (w p.2))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
    apply hv.op_fst_snd B.continuous₂ _ hw
    exact ⟨‖B‖,fun x y => B.le_opNorm₂ x y⟩
  have hk : Integrable (Function.uncurry k)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) :=
    hprod.indicator (measurableSet_le measurable_fst measurable_snd)
  have hleft (t : ℝ) (ht : t∈Icc a b) :
      (∫ s in Icc a b,k s t)=B (∫ s in a..t,v s) (w t) := by
    have hset : Iic t∩Icc a b=Icc a t := by
      ext s
      simp only [mem_inter_iff,mem_Iic,mem_Icc]
      constructor <;> intro hs <;> constructor <;> grind
    calc
      _ = ∫ s in Icc a b,(Iic t).indicator (fun s => B (v s) (w t)) s := rfl
      _ = ∫ s in Icc a t,B (v s) (w t) := by
        rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,hset]
      _ = B (∫ s in Icc a t,v s) (w t) :=
        (B.flip (w t)).integral_comp_comm (hv.mono_set (Icc_subset_Icc le_rfl ht.2))
      _ = _ := by rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le ht.1]
  have hright (s : ℝ) (hs : s∈Icc a b) :
      (∫ t in Icc a b,k s t)=B (v s) (∫ t in s..b,w t) := by
    have hset : Ici s∩Icc a b=Icc s b := by
      ext t
      simp only [mem_inter_iff,mem_Ici,mem_Icc]
      constructor <;> intro ht <;> constructor <;> grind
    calc
      _ = ∫ t in Icc a b,(Ici s).indicator (fun t => B (v s) (w t)) t := rfl
      _ = ∫ t in Icc s b,B (v s) (w t) := by
        rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,hset]
      _ = B (v s) (∫ t in Icc s b,w t) :=
        (B (v s)).integral_comp_comm (hw.mono_set (Icc_subset_Icc hs.1 le_rfl))
      _ = _ := by rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hs.2]
  calc
    _ = ∫ t in Icc a b,∫ s in Icc a b,k s t :=
      setIntegral_congr_fun measurableSet_Icc (fun t ht => (hleft t ht).symm)
    _ = ∫ s in Icc a b,∫ t in Icc a b,k s t := (integral_integral_swap hk).symm
    _ = _ := setIntegral_congr_fun measurableSet_Icc hright

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace H] in
theorem integrable_left {a b : ℝ} {f : ℝ → E} {w : ℝ → F}
    (hf : ContinuousOn f (Icc a b)) (hw : IntegrableOn w (Icc a b)) :
    IntegrableOn (fun t => B (f t) (w t)) (Icc a b) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply (hw.norm.const_mul (‖B‖*C)).mono'
    ((B.continuous₂.comp_aestronglyMeasurable
      ((hf.aestronglyMeasurable measurableSet_Icc).prodMk hw.aestronglyMeasurable)))
  filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t ht
  exact (B.le_opNorm₂ _ _).trans (by
    have he := mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg B)
    exact mul_le_mul_of_nonneg_right he (norm_nonneg _))

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace H] in
theorem integrable_right {a b : ℝ} {v : ℝ → E} {g : ℝ → F}
    (hv : IntegrableOn v (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn (fun t => B (v t) (g t)) (Icc a b) :=
  integrable_left B.flip hg hv

theorem integral_cross {a b : ℝ} (hab : a≤b) {v : ℝ → E} {w : ℝ → F}
    (hv : IntegrableOn v (Icc a b)) (hw : IntegrableOn w (Icc a b)) :
    B (∫ s in a..b,v s) (∫ s in a..b,w s)=
      (∫ t in Icc a b,B (v t) (∫ s in a..t,w s))+
      ∫ t in Icc a b,B (∫ s in a..t,v s) (w t) := by
  have hvab : IntervalIntegrable v volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hv
  have hwab : IntervalIntegrable w volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hw
  have hwu : IntegrableOn w (uIcc a b) := by rwa [uIcc_of_le hab]
  have hwc : ContinuousOn (fun t => ∫ s in a..t,w s) (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := b) hwu
    rwa [uIcc_of_le hab] at h
  have hi := integrable_right B hv hwc
  have he := integral_primitive B hv hw
  have htail (t : ℝ) (ht : t∈Icc a b) :
      (∫ s in t..b,w s)=(∫ s in a..b,w s)-∫ s in a..t,w s := by
    have hwat : IntervalIntegrable w volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hw.mono_set (Icc_subset_Icc le_rfl ht.2))
    exact (intervalIntegral.integral_interval_sub_left hwab hwat).symm
  have he' : (∫ t in Icc a b,B (∫ s in a..t,v s) (w t))=
      B (∫ s in a..b,v s) (∫ s in a..b,w s)-
      ∫ t in Icc a b,B (v t) (∫ s in a..t,w s) := by
    calc
      _ = ∫ t in Icc a b,B (v t) ((∫ s in a..b,w s)-∫ s in a..t,w s) :=
        he.trans (setIntegral_congr_fun measurableSet_Icc
          (fun t ht => congrArg (B (v t)) (htail t ht)))
      _ = (∫ t in Icc a b,B (v t) (∫ s in a..b,w s))-
          ∫ t in Icc a b,B (v t) (∫ s in a..t,w s) := by
        simp_rw [map_sub]
        exact integral_sub ((B.flip _).integrable_comp hv) hi
      _ = _ := by
        rw [integral_left B hv,integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hab]
  rw [he']
  abel

theorem chain {a b : ℝ} (hab : a≤b) {f v : ℝ → E} {g w : ℝ → F}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hv : IntegrableOn v (Icc a b)) (hw : IntegrableOn w (Icc a b))
    (hpf : ∀ t∈Icc a b,f t-f a=∫ s in a..t,v s)
    (hpg : ∀ t∈Icc a b,g t-g a=∫ s in a..t,w s) :
    B (f b) (g b)-B (f a) (g a)=
      ∫ t in Icc a b,(B (v t) (g t)+B (f t) (w t)) := by
  have hfc (t : ℝ) (ht : t∈Icc a b) : f t=f a+∫ s in a..t,v s :=
    (eq_add_of_sub_eq (hpf t ht)).trans (add_comm _ _)
  have hgc (t : ℝ) (ht : t∈Icc a b) : g t=g a+∫ s in a..t,w s :=
    (eq_add_of_sub_eq (hpg t ht)).trans (add_comm _ _)
  have hwu : IntegrableOn w (uIcc a b) := by rwa [uIcc_of_le hab]
  have hvu : IntegrableOn v (uIcc a b) := by rwa [uIcc_of_le hab]
  have hpcv : ContinuousOn (fun t => ∫ s in a..t,v s) (Icc a b) := by
    simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hvu
  have hpcw : ContinuousOn (fun t => ∫ s in a..t,w s) (Icc a b) := by
    simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hwu
  have h1 : IntegrableOn (fun t => B (v t) (g a)) (Icc a b) := (B.flip _).integrable_comp hv
  have h2 : IntegrableOn (fun t => B (f a) (w t)) (Icc a b) := (B _).integrable_comp hw
  have h3 := integrable_right B hv hpcw
  have h4 := integrable_left B hpcv hw
  have he1 : (∫ t in Icc a b,B (v t) (g t))=
      B (∫ s in a..b,v s) (g a)+∫ t in Icc a b,B (v t) (∫ s in a..t,w s) := by
    calc
      _ = ∫ t in Icc a b,(B (v t) (g a)+B (v t) (∫ s in a..t,w s)) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro t ht
        dsimp only
        rw [hgc t ht,map_add]
      _ = (∫ t in Icc a b,B (v t) (g a))+∫ t in Icc a b,B (v t) (∫ s in a..t,w s) :=
        integral_add h1 h3
      _ = _ := by rw [integral_left B hv,integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab]
  have he2 : (∫ t in Icc a b,B (f t) (w t))=
      B (f a) (∫ s in a..b,w s)+∫ t in Icc a b,B (∫ s in a..t,v s) (w t) := by
    calc
      _ = ∫ t in Icc a b,(B (f a) (w t)+B (∫ s in a..t,v s) (w t)) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro t ht
        dsimp only
        rw [hfc t ht,B.map_add,add_apply]
      _ = (∫ t in Icc a b,B (f a) (w t))+∫ t in Icc a b,B (∫ s in a..t,v s) (w t) :=
        integral_add h2 h4
      _ = _ := by rw [integral_right B hw,integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab]
  have hsplit : (∫ t in Icc a b,(B (v t) (g t)+B (f t) (w t)))=
      B (∫ s in a..b,v s) (g a)+B (f a) (∫ s in a..b,w s)+
      (∫ t in Icc a b,B (v t) (∫ s in a..t,w s))+
      ∫ t in Icc a b,B (∫ s in a..t,v s) (w t) := by
    calc
      _ = (∫ t in Icc a b,B (v t) (g t))+(∫ t in Icc a b,B (f t) (w t)) :=
        integral_add (integrable_right B hv hg) (integrable_left B hf hw)
      _ = _ := by rw [he1,he2]; abel
  rw [hsplit,hfc b ⟨hab,le_rfl⟩,hgc b ⟨hab,le_rfl⟩]
  simp only [map_add,add_apply]
  rw [integral_cross B hab hv hw]
  abel

end
end YangMillsUniqueness.BilinearPrimitiveChain
