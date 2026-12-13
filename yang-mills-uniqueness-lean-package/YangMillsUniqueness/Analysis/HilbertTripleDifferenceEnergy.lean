import YangMillsUniqueness.Analysis.HilbertTripleEnergy

/-! Genuine difference classes and energy for two actual Hilbert-triple
paths. The Bochner primitive and the Lp subtraction representatives are
proved for the SAME difference, rather than presumed pointwise. -/
namespace YangMillsUniqueness.HilbertTripleDifferenceEnergy
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private theorem integral_sub_class {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T t : ℝ}
    (f g : Lp E 2 (volume.restrict (Icc (0 : ℝ) T))) (ht : t∈Icc 0 T) :
    (∫ s in 0..t,(f-g) s)=(∫ s in 0..t,f s)-∫ s in 0..t,g s := by
  have hf : IntegrableOn f (Icc (0 : ℝ) T) := (Lp.memLp f).integrable (by norm_num)
  have hg : IntegrableOn g (Icc (0 : ℝ) T) := (Lp.memLp g).integrable (by norm_num)
  have hsub : Ioc (0 : ℝ) t⊆Icc 0 T := fun _ hs => ⟨hs.1.le,hs.2.trans ht.2⟩
  have he : (f-g) =ᵐ[volume.restrict (Ioc (0 : ℝ) t)] fun s => f s-g s :=
    ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_sub f g)
  simp only [intervalIntegral.integral_of_le ht.1]
  exact (integral_congr_ae he).trans (integral_sub (hf.mono_set hsub) (hg.mono_set hsub))

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem value_sub_ae {J : Type*} [MeasurableSpace J] {μ : Measure J}
    (i : V →L[ℝ] H) (q r : Lp V 2 μ) (u v : J → H)
    (hq : (fun t => i (q t)) =ᵐ[μ] u) (hr : (fun t => i (r t)) =ᵐ[μ] v) :
    (fun t => i ((q-r) t)) =ᵐ[μ] fun t => u t-v t := by
  filter_upwards [Lp.coeFn_sub q r,hq,hr] with t he hqt hrt
  rw [he]
  change i (q t-r t)=u t-v t
  rw [map_sub,hqt,hrt]

variable {T : ℝ} (i : V →L[ℝ] H) (u v : ℝ → H)
  (f g : Lp (StrongDual ℝ V) 2 (volume.restrict (Icc (0 : ℝ) T)))
  (hp : ∀ t∈Icc 0 T,HilbertTripleDuality.pivot i (u t)-HilbertTripleDuality.pivot i (u 0)=
    ∫ s in 0..t,f s)
  (hr : ∀ t∈Icc 0 T,HilbertTripleDuality.pivot i (v t)-HilbertTripleDuality.pivot i (v 0)=
    ∫ s in 0..t,g s)

include hp hr in
theorem primitive_sub {t : ℝ} (ht : t∈Icc 0 T) :
    HilbertTripleDuality.pivot i (u t-v t)-HilbertTripleDuality.pivot i (u 0-v 0)=
      ∫ s in 0..t,(f-g) s := by
  calc
    _ = (HilbertTripleDuality.pivot i (u t)-HilbertTripleDuality.pivot i (u 0))-
        (HilbertTripleDuality.pivot i (v t)-HilbertTripleDuality.pivot i (v 0)) := by
      simp only [map_sub]
      abel
    _ = (∫ s in 0..t,f s)-∫ s in 0..t,g s := by rw [hp t ht,hr t ht]
    _ = _ := (integral_sub_class f g ht).symm

variable (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
  (q r : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)))
  (hq : (fun t => i (q t)) =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u)
  (hqv : (fun t => i (r t)) =ᵐ[volume.restrict (Icc (0 : ℝ) T)] v)

include hu hv hq hqv hp hr in
theorem energy_between (hT : 0<T) {s t : ℝ} (hs : s∈Icc 0 T) (ht : t∈Icc 0 T) :
    ‖u t-v t‖^2-‖u s-v s‖^2=2*∫ a in s..t,(f-g) a ((q-r) a) :=
  HilbertTripleEnergy.energy_between i (fun t => u t-v t) (hu.sub hv) (q-r) (f-g)
    (value_sub_ae i q r u v hq hqv) (fun _ ht => primitive_sub i u v f g hp hr ht) hT hs ht

include hu hv hq hqv hp hr in
theorem energy_zero_initial (hT : 0<T) (hzero : u 0=v 0) {t : ℝ} (ht : t∈Icc 0 T) :
    ‖u t-v t‖^2=2*∫ a in 0..t,(f-g) a ((q-r) a) := by
  have he := energy_between i u v f g hp hr hu hv q r hq hqv hT
    (show (0 : ℝ)∈Icc 0 T from ⟨le_rfl,hT.le⟩) ht
  simpa only [hzero,sub_self,norm_zero,zero_pow (by norm_num : (2 : ℕ)≠0),sub_zero] using he

include hu hv hq hqv hp hr in
theorem energy_absolutelyContinuous (hT : 0<T) :
    PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval (fun t => ‖u t-v t‖^2) 0 T :=
  HilbertTripleEnergy.energy_absolutelyContinuous i (fun t => u t-v t) (hu.sub hv) (q-r) (f-g)
    (value_sub_ae i q r u v hq hqv) (fun _ ht => primitive_sub i u v f g hp hr ht) hT

end
end YangMillsUniqueness.HilbertTripleDifferenceEnergy
