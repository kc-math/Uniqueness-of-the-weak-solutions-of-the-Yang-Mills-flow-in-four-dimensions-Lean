import YangMillsUniqueness.Analysis.WeakTimeEnergy
import YangMillsUniqueness.Gauge.ForcedMatrixEstimate
import YangMillsUniqueness.Analysis.OverlapLpEstimate

/-!
# Forced overlap bounds with a genuine weak time derivative

The actual energy identity and a continuous prefix maximum replace the
classical pointwise differentiability assumption in the overlap ODE.
The sufficient constants are two in the norm bound and eight in the
time-energy bound. No energy identity, primitive or derivative of the
norm is assumed. Application to constructed spacetime representatives
and the geometric overlap equations remains separate.
-/

namespace YangMillsUniqueness.WeakForcedSkewEstimate
noncomputable section
open MeasureTheory Set Filter Geometry
open scoped Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem norm_le_two_integral {T : ℝ} (hT : 0<T) {A v : ℝ → H} {g : ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 T)) (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hweak : Model.HasWeakTimeDerivative A v T) (hg : IntegrableOn g (Icc 0 T))
    (hg0 : ∀ u∈Icc 0 T,0≤g u)
    (hpair : ∀ᵐ u ∂volume.restrict (Icc 0 T),inner ℝ (A u) (v u)≤‖A u‖*g u)
    (hzero : A 0=0) :
    ∀ t∈Icc 0 T,‖A t‖≤2*∫ u in Icc 0 t,g u := by
  intro t ht
  have hsub : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc_right ht.2
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr ht.1) (hA.norm.mono hsub)
  have hst : s∈Icc 0 T := hsub hs
  have hsubS : Icc (0 : ℝ) s⊆Icc 0 t := Icc_subset_Icc_right hs.2
  have henergy := WeakTimeEnergy.norm_sq_sub_eq_setIntegral hT hA hv hweak
    (show (0 : ℝ)∈Icc 0 T from ⟨le_rfl,hT.le⟩) hst hs.1
  rw [hzero,norm_zero,zero_pow (by norm_num : (2 : ℕ)≠0),sub_zero] at henergy
  have hmajor : IntegrableOn (fun u => ‖A s‖*g u) (Icc 0 s) :=
    (hg.mono_set (hsubS.trans hsub)).const_mul _
  have hrate : IntegrableOn (fun u => inner ℝ (A u) (v u)) (Icc 0 s) :=
    (WeakTimeEnergy.integrable_pairing hA hv).mono_set (hsubS.trans hsub)
  have hbound : (∫ u in Icc 0 s,inner ℝ (A u) (v u))≤
      ‖A s‖*(∫ u in Icc 0 s,g u) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hrate hmajor
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsubS.trans hsub) hpair,
      self_mem_ae_restrict measurableSet_Icc] with u hu hum
    exact hu.trans (mul_le_mul_of_nonneg_right
      (show ‖A u‖≤‖A s‖ from hmax (hsubS hum)) (hg0 u (hsub (hsubS hum))))
  have hprefix : (∫ u in Icc 0 s,g u)≤∫ u in Icc 0 t,g u := by
    apply setIntegral_mono_set (hg.mono_set hsub)
    · exact (ae_restrict_iff' measurableSet_Icc).mpr
        (Eventually.of_forall fun u hu => hg0 u (hsub hu))
    · exact Eventually.of_forall fun u hu => hsubS hu
  have hsq : ‖A s‖^2≤2*‖A s‖*(∫ u in Icc 0 t,g u) := by
    have hm := mul_le_mul_of_nonneg_left hprefix (norm_nonneg (A s))
    nlinarith
  have hi : 0≤∫ u in Icc 0 t,g u := setIntegral_nonneg measurableSet_Icc
    (fun u hu => hg0 u (hsub hu))
  have hm : ‖A s‖≤2*∫ u in Icc 0 t,g u := by
    by_cases hz : ‖A s‖=0
    · rw [hz]
      positivity
    · have hp : 0<‖A s‖ := (norm_nonneg _).lt_of_ne' hz
      nlinarith
  exact (show ‖A t‖≤‖A s‖ from hmax ⟨ht.1,le_rfl⟩).trans hm

theorem matrix_overlap_norm_le {rank : ℕ} {T : ℝ} (hT : 0<T)
    {A v Q si sj σi σj : ℝ → MatrixFiber rank}
    (hA : ContinuousOn A (Icc 0 T)) (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hweak : Model.HasWeakTimeDerivative A v T)
    (hσi : MemLp σi 2 (volume.restrict (Icc 0 T)))
    (hσj : MemLp σj 2 (volume.restrict (Icc 0 T)))
    (hQleft : ∀ᵐ u ∂volume.restrict (Icc 0 T),MatrixFiber.transpose (Q u)*Q u=1)
    (hQright : ∀ᵐ u ∂volume.restrict (Icc 0 T),Q u*MatrixFiber.transpose (Q u)=1)
    (hsi : ∀ᵐ u ∂volume.restrict (Icc 0 T),MatrixFiber.transpose (si u)= -si u)
    (hsj : ∀ᵐ u ∂volume.restrict (Icc 0 T),MatrixFiber.transpose (sj u)= -sj u)
    (hODE : ∀ᵐ u ∂volume.restrict (Icc 0 T),v u=
      A u*sj u-si u*A u+(Q u*σj u-σi u*Q u)) (hzero : A 0=0) :
    ∀ t∈Icc 0 T,‖A t‖≤2*∫ u in Icc 0 t,(‖σi u‖+‖σj u‖) := by
  apply norm_le_two_integral hT hA hv hweak
    ((hσi.integrable (by norm_num)).norm.add (hσj.integrable (by norm_num)).norm)
    (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ hzero
  filter_upwards [hQleft,hQright,hsi,hsj,hODE] with u hQl hQr hSiu hSju hVu
  rw [hVu,inner_add_right,Gauge.inner_two_sided_skew_zero _ _ _ hSiu hSju,zero_add]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (Gauge.norm_overlap_forcing_le _ _ _ hQl hQr) (norm_nonneg _))

theorem matrix_overlap_norm_sq_le {rank : ℕ} {T : ℝ} (hT : 0<T)
    {A v Q si sj σi σj : ℝ → MatrixFiber rank}
    (hA : ContinuousOn A (Icc 0 T)) (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hweak : Model.HasWeakTimeDerivative A v T)
    (hσi : MemLp σi 2 (volume.restrict (Icc 0 T)))
    (hσj : MemLp σj 2 (volume.restrict (Icc 0 T)))
    (hQleft : ∀ᵐ u ∂volume.restrict (Icc 0 T),MatrixFiber.transpose (Q u)*Q u=1)
    (hQright : ∀ᵐ u ∂volume.restrict (Icc 0 T),Q u*MatrixFiber.transpose (Q u)=1)
    (hsi : ∀ᵐ u ∂volume.restrict (Icc 0 T),MatrixFiber.transpose (si u)= -si u)
    (hsj : ∀ᵐ u ∂volume.restrict (Icc 0 T),MatrixFiber.transpose (sj u)= -sj u)
    (hODE : ∀ᵐ u ∂volume.restrict (Icc 0 T),v u=
      A u*sj u-si u*A u+(Q u*σj u-σi u*Q u)) (hzero : A 0=0) :
    ∀ t∈Icc 0 T,‖A t‖^2≤8*t*∫ u in Icc 0 t,(‖σi u‖^2+‖σj u‖^2) := by
  intro t ht
  have hn := matrix_overlap_norm_le hT hA hv hweak hσi hσj hQleft hQright hsi hsj hODE hzero t ht
  have hi : 0≤∫ u in Icc 0 t,(‖σi u‖+‖σj u‖) :=
    integral_nonneg (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hs := (sq_le_sq₀ (norm_nonneg (A t)) (mul_nonneg (by norm_num) hi)).mpr hn
  have hσit := hσi.mono_measure (Measure.restrict_mono_set volume (Icc_subset_Icc_right ht.2))
  have hσjt := hσj.mono_measure (Measure.restrict_mono_set volume (Icc_subset_Icc_right ht.2))
  have hcs := OverlapLpEstimate.integral_norm_add_sq_le_length ht.1 hσit hσjt
  nlinarith

end
end YangMillsUniqueness.WeakForcedSkewEstimate
