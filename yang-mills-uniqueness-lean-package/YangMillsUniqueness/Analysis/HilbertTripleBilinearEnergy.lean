import YangMillsUniqueness.Analysis.HilbertTripleDifferenceEnergy

/-! Polarization of the proved weak energy rule gives the actual cross
energy identity. Both paths have only dual-valued time derivatives;
their completed-space representatives are used almost everywhere. -/
namespace YangMillsUniqueness.HilbertTripleBilinearEnergy
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}
  (i : V →L[ℝ] H) (u v : ℝ → H)
  (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
  (q r : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)))
  (f g : Lp (StrongDual ℝ V) 2 (volume.restrict (Icc (0 : ℝ) T)))
  (hq : (fun t => i (q t)) =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u)
  (hr : (fun t => i (r t)) =ᵐ[volume.restrict (Icc (0 : ℝ) T)] v)
  (hp : ∀ t∈Icc 0 T,HilbertTripleDuality.pivot i (u t)-HilbertTripleDuality.pivot i (u 0)=∫ s in 0..t,f s)
  (hg : ∀ t∈Icc 0 T,HilbertTripleDuality.pivot i (v t)-HilbertTripleDuality.pivot i (v 0)=∫ s in 0..t,g s)

theorem cross_rate_integrable : IntegrableOn (fun t => f t (r t)+g t (q t)) (Icc (0 : ℝ) T) :=
  (HilbertTripleWeakEnergy.integrable_rate r f).add (HilbertTripleWeakEnergy.integrable_rate q g)

include hu hv hq hr hp hg in
theorem cross_primitive (hT : 0<T) {t : ℝ} (ht : t∈Icc 0 T) :
    inner ℝ (u t) (v t)-inner ℝ (u 0) (v 0)=∫ s in 0..t,f s (r s)+g s (q s) := by
  have hU := HilbertTripleEnergy.energy_primitive i u hu q f hq hp hT t ht
  have hV := HilbertTripleEnergy.energy_primitive i v hv r g hr hg hT t ht
  have hD := HilbertTripleDifferenceEnergy.energy_between i u v f g hp hg hu hv q r hq hr hT
    (show (0 : ℝ)∈Icc 0 T from ⟨le_rfl,hT.le⟩) ht
  rw [norm_sub_sq_real,norm_sub_sq_real] at hD
  simp only [intervalIntegral.integral_of_le ht.1,←integral_Icc_eq_integral_Ioc] at hU hV hD ⊢
  have hs : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hF := (HilbertTripleWeakEnergy.integrable_rate q f).mono_set hs
  have hG := (HilbertTripleWeakEnergy.integrable_rate r g).mono_set hs
  have hX := (cross_rate_integrable q r f g).mono_set hs
  have he : (fun s => (f-g) s ((q-r) s)) =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
      fun s => (f s (q s)+g s (r s))-(f s (r s)+g s (q s)) := by
    filter_upwards [Lp.coeFn_sub f g,Lp.coeFn_sub q r] with s hfg hqr
    rw [hfg,hqr]
    change f s (q s-r s)-g s (q s-r s)=_
    rw [map_sub,map_sub]
    ring
  have hI : (∫ s in Icc 0 t,(f-g) s ((q-r) s))=
      ((∫ s in Icc 0 t,f s (q s))+(∫ s in Icc 0 t,g s (r s)))-
        ∫ s in Icc 0 t,f s (r s)+g s (q s) := by
    exact (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hs he)).trans
      ((integral_sub (hF.add hG) hX).trans (congrArg
        (fun z : ℝ => z-∫ s in Icc 0 t,f s (r s)+g s (q s)) (integral_add hF hG)))
  rw [hI] at hD
  linarith

include hu hv hq hr hp hg in
theorem cross_between (hT : 0<T) {s t : ℝ} (hs : s∈Icc 0 T) (ht : t∈Icc 0 T) :
    inner ℝ (u t) (v t)-inner ℝ (u s) (v s)=∫ a in s..t,f a (r a)+g a (q a) := by
  have hi := cross_rate_integrable q r f g
  have h0s : IntervalIntegrable (fun a => f a (r a)+g a (q a)) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hi.mono_set (Icc_subset_Icc le_rfl hs.2))
  have h0t : IntervalIntegrable (fun a => f a (r a)+g a (q a)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hi.mono_set (Icc_subset_Icc le_rfl ht.2))
  rw [←intervalIntegral.integral_interval_sub_left h0t h0s,
    ←cross_primitive i u v hu hv q r f g hq hr hp hg hT ht,
    ←cross_primitive i u v hu hv q r f g hq hr hp hg hT hs]
  abel

include hu hv hq hr hp hg in
theorem cross_absolutelyContinuous (hT : 0<T) :
    PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval (fun t => inner ℝ (u t) (v t)) 0 T :=
  IntegrableScalarPrimitive.absolutelyContinuous (cross_rate_integrable q r f g)
    (fun _ ht => cross_primitive i u v hu hv q r f g hq hr hp hg hT ht)

end
end YangMillsUniqueness.HilbertTripleBilinearEnergy
