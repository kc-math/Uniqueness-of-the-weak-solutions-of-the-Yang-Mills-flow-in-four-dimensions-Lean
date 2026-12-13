import YangMillsUniqueness.Analysis.EndpointDifferenceIntegrals
import YangMillsUniqueness.Analysis.L2ZeroExtension
import YangMillsUniqueness.Analysis.WeakTimeDerivative

/-!
# A genuine primitive from weak limits of actual time differences

Only continuity of the target curve and the almost-everywhere formula for
its backward difference quotients are assumed. The weak L2 limit is proved
to be the curve's Bochner velocity by the endpoint integral calculation.
In particular, no time derivative of the target curve is a hypothesis.
-/

namespace YangMillsUniqueness.PrimitiveOfDifferenceLimit

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ} {F : ℝ → H} {h : ℕ → ℝ}

theorem of_weak_limit {l : Filter ℕ} [NeBot l]
    (hF : Continuous F) (hpos : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    (u : ℕ → Lp H 2 (volume.restrict (Icc (0 : ℝ) T)))
    (v : Lp H 2 (volume.restrict (Icc (0 : ℝ) T))) (hle : l ≤ atTop)
    (hq : ∀ n, u n =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
      fun t => (h n)⁻¹ • (F t-F (t-h n)))
    (hw : ∀ z : Lp H 2 (volume.restrict (Icc (0 : ℝ) T)),
      Tendsto (fun n => inner ℝ (u n) z) l (𝓝 (inner ℝ v z))) :
    ∀ t ∈ Icc (0 : ℝ) T, F t-F 0 =
      ∫ s in 0..t, L2ZeroExtension.extend volume (Icc (0 : ℝ) T) measurableSet_Icc v s := by
  intro t ht
  have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := fun _ hs => ⟨hs.1.le, hs.2.trans ht.2⟩
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
  let L : Lp H 2 ν →L[ℝ] H := WeakTimeDerivative.setIntegralL ν (Ioc 0 t)
    measurableSet_Ioc (measure_lt_top ν _).ne
  have hL (w : Lp H 2 ν) : L w = ∫ s in 0..t, w s := by
    rw [WeakTimeDerivative.setIntegralL_apply]
    change (∫ s, w s ∂(volume.restrict (Icc (0 : ℝ) T)).restrict (Ioc 0 t)) = _
    rw [Measure.restrict_restrict_of_subset hsub, intervalIntegral.integral_of_le ht.1]
  have hLn (n : ℕ) : L (u n) = ∫ s in 0..t, (h n)⁻¹ • (F s-F (s-h n)) := by
    rw [hL, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae (ae_mono (Measure.restrict_mono_set volume hsub) (hq n))
  have hp : Tendsto h atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hpos⟩
  have hs : Tendsto (fun n => L (u n)) l (𝓝 (F t-F 0)) := by
    simpa only [hLn,Function.comp_def] using
      ((EndpointDifferenceIntegrals.tendsto_integral_difference hF t).comp hp).mono_left hle
  have he := WeakTimeDerivative.image_eq_of_weak_and_strong L hw hs
  rw [he, hL, intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht.1, L2ZeroExtension.integral_subset volume
      (Icc (0 : ℝ) T) measurableSet_Icc v measurableSet_Ioc hsub]

theorem exists_velocity {C : ℝ}
    (hF : Continuous F) (hpos : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    (u : ℕ → Lp H 2 (volume.restrict (Icc (0 : ℝ) T)))
    (hq : ∀ n, u n =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
      fun t => (h n)⁻¹ • (F t-F (t-h n)))
    (hb : ∀ n, ‖u n‖ ≤ C) :
    ∃ v : Lp H 2 (volume.restrict (Icc (0 : ℝ) T)), ‖v‖ ≤ C ∧
      (∀ t ∈ Icc (0 : ℝ) T, F t-F 0 =
        ∫ s in 0..t, L2ZeroExtension.extend volume (Icc (0 : ℝ) T) measurableSet_Icc v s) ∧
      ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
        ∀ z : Lp H 2 (volume.restrict (Icc (0 : ℝ) T)),
          Tendsto (fun n => inner ℝ (u n) z) l (𝓝 (inner ℝ v z)) := by
  obtain ⟨v, hv, l, hl, hle, hw⟩ := HilbertWeakCompactness.exists_weak_limit_refinement
    (f := atTop) (Eventually.of_forall hb)
  letI : NeBot l := hl
  exact ⟨v, hv, of_weak_limit hF hpos hlim u v hle hq hw, l, hl, hle, hw⟩

end
end YangMillsUniqueness.PrimitiveOfDifferenceLimit
