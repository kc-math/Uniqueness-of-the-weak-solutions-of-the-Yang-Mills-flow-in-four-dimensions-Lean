import YangMillsUniqueness.Analysis.HilbertTripleBilinearEnergy

/-! A bounded symmetric pivot operator with an actual completed-space
lift transports the dual primitive. Polarization then proves its weighted
quadratic energy rule; no weighted energy identity is assumed. -/
namespace YangMillsUniqueness.HilbertTripleOperatorEnergy
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (i : V →L[ℝ] H) (A : H →L[ℝ] H) (B : V →L[ℝ] V)
  (hB : ∀ z,i (B z)=A (i z))
  (hA : ∀ x y,inner ℝ (A x) y=inner ℝ x (A y))

def dual : StrongDual ℝ V →L[ℝ] StrongDual ℝ V :=
  (ContinuousLinearMap.compL ℝ V V ℝ).flip B

include hB hA in
theorem pivot_transport (x : H) : HilbertTripleDuality.pivot i (A x)=dual B (HilbertTripleDuality.pivot i x) := by
  apply ContinuousLinearMap.ext
  intro z
  change inner ℝ (A x) (i z)=inner ℝ x (i (B z))
  rw [hB,hA]

variable {T : ℝ}

def valueClass (q : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) :
    Lp V 2 (volume.restrict (Icc (0 : ℝ) T)) := B.compLpL 2 _ q

def rateClass (f : Lp (StrongDual ℝ V) 2 (volume.restrict (Icc (0 : ℝ) T))) :
    Lp (StrongDual ℝ V) 2 (volume.restrict (Icc (0 : ℝ) T)) := (dual B).compLpL 2 _ f

theorem valueClass_ae (q : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) :
    valueClass B q =ᵐ[volume.restrict (Icc (0 : ℝ) T)] fun t => B (q t) := B.coeFn_compLpL q

theorem rateClass_ae (f : Lp (StrongDual ℝ V) 2 (volume.restrict (Icc (0 : ℝ) T))) :
    rateClass B f =ᵐ[volume.restrict (Icc (0 : ℝ) T)] fun t => dual B (f t) := (dual B).coeFn_compLpL f

theorem rate_integrable (q : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)))
    (f : Lp (StrongDual ℝ V) 2 (volume.restrict (Icc (0 : ℝ) T))) :
    IntegrableOn (fun t => f t (B (q t))) (Icc (0 : ℝ) T) := by
  apply (HilbertTripleWeakEnergy.integrable_rate (valueClass B q) f).congr
  filter_upwards [valueClass_ae B q] with t ht
  exact congrArg (fun z : V => f t z) ht

theorem cross_rate_integrable (q r : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)))
    (f g : Lp (StrongDual ℝ V) 2 (volume.restrict (Icc (0 : ℝ) T))) :
    IntegrableOn (fun t => f t (B (r t))+g t (B (q t))) (Icc (0 : ℝ) T) :=
  (rate_integrable B r f).add (rate_integrable B q g)

include hB in
theorem value_transport (q : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) (u : ℝ → H)
    (hq : (fun t => i (q t)) =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u) :
    (fun t => i (valueClass B q t)) =ᵐ[volume.restrict (Icc (0 : ℝ) T)] fun t => A (u t) := by
  filter_upwards [valueClass_ae B q,hq] with t he hu
  rw [he,hB,hu]

include hB hA in
theorem primitive_transport (u : ℝ → H)
    (f : Lp (StrongDual ℝ V) 2 (volume.restrict (Icc (0 : ℝ) T)))
    (hp : ∀ t∈Icc 0 T,HilbertTripleDuality.pivot i (u t)-HilbertTripleDuality.pivot i (u 0)=∫ s in 0..t,f s)
    {t : ℝ} (ht : t∈Icc 0 T) :
    HilbertTripleDuality.pivot i (A (u t))-HilbertTripleDuality.pivot i (A (u 0))=
      ∫ s in 0..t,rateClass B f s := by
  have hfi : IntegrableOn f (Icc (0 : ℝ) T) := (Lp.memLp f).integrable (by norm_num)
  have hi : IntervalIntegrable f volume 0 t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hfi.mono_set (Icc_subset_Icc le_rfl ht.2))
  have hs : Ioc (0 : ℝ) t⊆Icc 0 T := fun _ hx => ⟨hx.1.le,hx.2.trans ht.2⟩
  calc
    _ = dual B (HilbertTripleDuality.pivot i (u t)-HilbertTripleDuality.pivot i (u 0)) := by
      rw [map_sub,pivot_transport i A B hB hA,pivot_transport i A B hB hA]
    _ = dual B (∫ s in 0..t,f s) := congrArg (dual B) (hp t ht)
    _ = ∫ s in 0..t,dual B (f s) := ((dual B).intervalIntegral_comp_comm hi).symm
    _ = _ := by
      simp only [intervalIntegral.integral_of_le ht.1]
      exact integral_congr_ae (EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hs (rateClass_ae B f)))

variable (u v : ℝ → H) (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
  (q r : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)))
  (f g : Lp (StrongDual ℝ V) 2 (volume.restrict (Icc (0 : ℝ) T)))
  (hq : (fun t => i (q t)) =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u)
  (hr : (fun t => i (r t)) =ᵐ[volume.restrict (Icc (0 : ℝ) T)] v)
  (hp : ∀ t∈Icc 0 T,HilbertTripleDuality.pivot i (u t)-HilbertTripleDuality.pivot i (u 0)=∫ s in 0..t,f s)
  (hg : ∀ t∈Icc 0 T,HilbertTripleDuality.pivot i (v t)-HilbertTripleDuality.pivot i (v 0)=∫ s in 0..t,g s)

include hB hA hu hv hq hr hp hg in
theorem cross_primitive (hT : 0<T) {t : ℝ} (ht : t∈Icc 0 T) :
    inner ℝ (u t) (A (v t))-inner ℝ (u 0) (A (v 0))=
      ∫ s in 0..t,f s (B (r s))+g s (B (q s)) := by
  have he := HilbertTripleBilinearEnergy.cross_primitive i u (fun t => A (v t)) hu
    (A.continuous.comp_continuousOn hv) q (valueClass B r) f (rateClass B g) hq
    (value_transport i A B hB r v hr) hp (fun _ ht => primitive_transport i A B hB hA v g hg ht) hT ht
  have hs : Ioc (0 : ℝ) t⊆Icc 0 T := fun _ hx => ⟨hx.1.le,hx.2.trans ht.2⟩
  apply he.trans
  simp only [intervalIntegral.integral_of_le ht.1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs (valueClass_ae B r),
    ae_restrict_of_ae_restrict_of_subset hs (rateClass_ae B g)] with s hq hg
  rw [hq,hg]
  rfl

include hB hA hu hq hp in
theorem quadratic_primitive (hT : 0<T) {t : ℝ} (ht : t∈Icc 0 T) :
    inner ℝ (u t) (A (u t))-inner ℝ (u 0) (A (u 0))=2*∫ s in 0..t,f s (B (q s)) := by
  have he := cross_primitive i A B hB hA u u hu hu q q f f hq hq hp hp hT ht
  have hf : (fun s => f s (B (q s))+f s (B (q s)))=fun s => 2*f s (B (q s)) := by
    funext s
    ring
  exact he.trans ((congrArg (fun w : ℝ → ℝ => ∫ s in 0..t,w s) hf).trans
    (intervalIntegral.integral_const_mul 2 _))

include hB hA hu hv hq hr hp hg in
theorem cross_between (hT : 0<T) {s t : ℝ} (hs : s∈Icc 0 T) (ht : t∈Icc 0 T) :
    inner ℝ (u t) (A (v t))-inner ℝ (u s) (A (v s))=
      ∫ a in s..t,f a (B (r a))+g a (B (q a)) := by
  have hi := cross_rate_integrable B q r f g
  have h0s : IntervalIntegrable (fun a => f a (B (r a))+g a (B (q a))) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hi.mono_set (Icc_subset_Icc le_rfl hs.2))
  have h0t : IntervalIntegrable (fun a => f a (B (r a))+g a (B (q a))) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hi.mono_set (Icc_subset_Icc le_rfl ht.2))
  rw [←intervalIntegral.integral_interval_sub_left h0t h0s,
    ←cross_primitive i A B hB hA u v hu hv q r f g hq hr hp hg hT ht,
    ←cross_primitive i A B hB hA u v hu hv q r f g hq hr hp hg hT hs]
  abel

include hB hA hu hq hp in
theorem quadratic_absolutelyContinuous (hT : 0<T) :
    PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval (fun t => inner ℝ (u t) (A (u t))) 0 T := by
  apply IntegrableScalarPrimitive.absolutelyContinuous ((rate_integrable B q f).const_mul 2)
  intro t ht
  rw [intervalIntegral.integral_const_mul]
  exact quadratic_primitive i A B hB hA u hu q f hq hp hT ht

end
end YangMillsUniqueness.HilbertTripleOperatorEnergy
