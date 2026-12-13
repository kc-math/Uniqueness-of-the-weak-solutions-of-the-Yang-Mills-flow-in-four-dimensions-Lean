import YangMillsUniqueness.Analysis.HilbertTripleWeakEnergy
import YangMillsUniqueness.Analysis.WeakTimeZeroConstant
import YangMillsUniqueness.Analysis.PrimitiveWeakDerivative
import YangMillsUniqueness.Analysis.IntegrableScalarPrimitive

/-! The actual endpoint energy chain rule for an H-continuous path with
an L2 V representative and the SAME L2 V-dual primitive derivative.
No V-valued endpoint or H-valued derivative is assumed. -/
namespace YangMillsUniqueness.HilbertTripleEnergy
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}
  (i : V →L[ℝ] H) (u : ℝ → H) (hu : ContinuousOn u (Icc 0 T))
  (q : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)))
  (f : Lp (StrongDual ℝ V) 2 (volume.restrict (Icc (0 : ℝ) T)))
  (hq : (fun t => i (q t)) =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u)
  (hp : ∀ t∈Icc 0 T,HilbertTripleDuality.pivot i (u t)-HilbertTripleDuality.pivot i (u 0)=
    ∫ s in 0..t,f s)

include hu hq hp in
theorem energy_primitive (hT : 0<T) : ∀ t∈Icc 0 T,
    ‖u t‖^2-‖u 0‖^2=2*∫ s in 0..t,f s (q s) := by
  let r : ℝ → ℝ := fun t => 2*f t (q t)
  have hr : IntegrableOn r (Icc 0 T) := (HilbertTripleWeakEnergy.integrable_rate q f).const_mul 2
  have hru : IntegrableOn r (uIcc 0 T) := by rwa [uIcc_of_le hT.le]
  have hpc : ContinuousOn (fun t => ∫ s in 0..t,r s) (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval hru
  let g : ℝ → ℝ := fun t => ‖u t‖^2-(‖u 0‖^2+∫ s in 0..t,r s)
  have hgc : ContinuousOn g (Icc 0 T) := (hu.norm.pow 2).sub (continuousOn_const.add hpc)
  have hweak : ∀ η,Model.IsTimeTest T η → (∫ t in Icc 0 T,g t*deriv η t)=0 := by
    intro η hη
    have hη1 : ContDiff ℝ 1 η := hη.1.of_le (by simp)
    have hη0 : η 0=0 := image_eq_zero_of_notMem_tsupport (fun ht => (hη.2.2 ht).1.false)
    have hηT : η T=0 := image_eq_zero_of_notMem_tsupport (fun ht => (hη.2.2 ht).2.false)
    have hE : IntegrableOn (fun t => ‖u t‖^2*deriv η t) (Icc 0 T) :=
      ((hu.norm.pow 2).mul hη1.continuous_deriv_one.continuousOn).integrableOn_compact isCompact_Icc
    have hP : IntegrableOn (fun t => (‖u 0‖^2+∫ s in 0..t,r s)*deriv η t) (Icc 0 T) :=
      ((continuousOn_const.add hpc).mul hη1.continuous_deriv_one.continuousOn).integrableOn_compact isCompact_Icc
    have hparts := PrimitiveWeakDerivative.integral_affine_primitive_mul_deriv
      (c := ‖u 0‖^2) hT.le hr hη1 hη0 hηT
    have he : (∫ t in Icc 0 T,r t*η t)=2*∫ t in Icc 0 T,η t*f t (q t) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => by dsimp only [r]; ring
    calc
      _ = (∫ t in Icc 0 T,‖u t‖^2*deriv η t)-
          ∫ t in Icc 0 T,(‖u 0‖^2+∫ s in 0..t,r s)*deriv η t := by
        change (∫ t in Icc 0 T,(‖u t‖^2-(‖u 0‖^2+∫ s in 0..t,r s))*deriv η t)=_
        simp_rw [sub_mul]
        exact integral_sub hE hP
      _ = 0 := by
        rw [HilbertTripleWeakEnergy.weak_energy i u hu q f hq hp hη,hparts,he]
        ring
  have hc := WeakTimeZeroConstant.eq_initial hT hgc hweak
  intro t ht
  have hzero : g t=0 := by
    rw [hc t ht]
    simp only [g,intervalIntegral.integral_same,add_zero,sub_self]
  have hint : (∫ s in 0..t,r s)=2*∫ s in 0..t,f s (q s) := by
    exact intervalIntegral.integral_const_mul 2 (fun s => f s (q s))
  dsimp only [g] at hzero
  rw [hint] at hzero
  linarith

include hu hq hp in
theorem energy_between (hT : 0<T) {s t : ℝ} (hs : s∈Icc 0 T) (ht : t∈Icc 0 T) :
    ‖u t‖^2-‖u s‖^2=2*∫ a in s..t,f a (q a) := by
  have hr := HilbertTripleWeakEnergy.integrable_rate q f
  have h0s : IntervalIntegrable (fun a => f a (q a)) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (hr.mono_set (Icc_subset_Icc le_rfl hs.2))
  have h0t : IntervalIntegrable (fun a => f a (q a)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hr.mono_set (Icc_subset_Icc le_rfl ht.2))
  have hInt := intervalIntegral.integral_interval_sub_left h0t h0s
  have hps := energy_primitive i u hu q f hq hp hT s hs
  have hpt := energy_primitive i u hu q f hq hp hT t ht
  rw [← hInt]
  linarith

include hu hq hp in
theorem energy_absolutelyContinuous (hT : 0<T) :
    PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval (fun t => ‖u t‖^2) 0 T := by
  apply IntegrableScalarPrimitive.absolutelyContinuous
    ((HilbertTripleWeakEnergy.integrable_rate q f).const_mul 2)
  intro t ht
  rw [intervalIntegral.integral_const_mul]
  exact energy_primitive i u hu q f hq hp hT t ht

end
end YangMillsUniqueness.HilbertTripleEnergy
