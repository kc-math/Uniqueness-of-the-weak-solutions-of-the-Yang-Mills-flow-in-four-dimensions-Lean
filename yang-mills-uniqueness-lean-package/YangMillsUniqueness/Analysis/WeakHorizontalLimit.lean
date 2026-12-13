import YangMillsUniqueness.Analysis.ContinuousTimeLpTest
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Stationarity passes to the same weak temporal velocity

Uniformly convergent continuous paths produce strong L2 time tests.
Pairing these tests with the retained bounded weak velocity proves the
limiting orthogonality almost everywhere. The proof tests every finite
measurable time set and uses the actual integral uniqueness theorem.
-/

namespace YangMillsUniqueness.WeakHorizontalLimit

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {T : ℝ} (hT : 0 ≤ T)

def test (U : Set ℝ) (hU : MeasurableSet U) (hfin : volume U ≠ ∞) (J : H →L[ℝ] H) :
    C(Icc (0 : ℝ) T, H) →L[ℝ] Lp H 2 (volume : Measure ℝ) :=
  (J.compLpL 2 volume).comp (ContinuousTimeLpTest.map hT U hU hfin)

theorem test_ae (U : Set ℝ) (hU : MeasurableSet U) (hfin : volume U ≠ ∞)
    (J : H →L[ℝ] H) (f : C(Icc (0 : ℝ) T, H)) :
    test hT U hU hfin J f =ᵐ[volume] U.indicator (fun t => J (ContinuousTimeLpTest.clamped hT f t)) := by
  filter_upwards [J.coeFn_compLpL (ContinuousTimeLpTest.map hT U hU hfin f),
    ContinuousTimeLpTest.map_ae hT U hU hfin f] with t ht hf
  change (J.compLpL 2 volume (ContinuousTimeLpTest.map hT U hU hfin f)) t = _
  rw [ht, hf]
  by_cases h : t ∈ U
  · rw [indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h, map_zero]

theorem inner_test_eq (U : Set ℝ) (hU : MeasurableSet U) (hfin : volume U ≠ ∞)
    (J : H →L[ℝ] H) (f : C(Icc (0 : ℝ) T, H)) (v : Lp H 2 (volume : Measure ℝ)) :
    inner ℝ v (test hT U hU hfin J f) =
      ∫ t in U, inner ℝ (v t) (J (ContinuousTimeLpTest.clamped hT f t)) := by
  rw [L2.inner_def]
  calc
    (∫ t, inner ℝ (v t) (test hT U hU hfin J f t)) =
        ∫ t, U.indicator (fun t => inner ℝ (v t) (J (ContinuousTimeLpTest.clamped hT f t))) t := by
      apply integral_congr_ae
      filter_upwards [test_ae hT U hU hfin J f] with t ht
      rw [ht]
      by_cases h : t ∈ U <;> simp [h]
    _ = _ := integral_indicator hU

theorem ae_orthogonal_of_weak_limit {l : Filter ℕ} [NeBot l]
    {q : ℕ → C(Icc (0 : ℝ) T, H)} {f : C(Icc (0 : ℝ) T, H)}
    {u : ℕ → Lp H 2 (volume : Measure ℝ)} {v : Lp H 2 (volume : Measure ℝ)} {C : ℝ}
    (J : H →L[ℝ] H) (hb : ∀ n, ‖u n‖ ≤ C)
    (hw : ∀ z : Lp H 2 (volume : Measure ℝ),
      Tendsto (fun n => inner ℝ (u n) z) l (𝓝 (inner ℝ v z)))
    (hq : Tendsto q l (𝓝 f))
    (horth : ∀ n, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      inner ℝ (u n t) (J (ContinuousTimeLpTest.clamped hT (q n) t)) = 0) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), inner ℝ (v t) (J (ContinuousTimeLpTest.clamped hT f t)) = 0 := by
  let g : ℝ → ℝ := fun t => inner ℝ (v t) (J (ContinuousTimeLpTest.clamped hT f t))
  have hg : Integrable g (volume.restrict (Icc 0 T)) := by
    have hh : Integrable (fun t => inner ℝ (v t) (test hT (Icc 0 T) measurableSet_Icc measure_Icc_lt_top.ne J f t))
        (volume.restrict (Icc 0 T)) :=
      (L2.integrable_inner v (test hT (Icc 0 T) measurableSet_Icc measure_Icc_lt_top.ne J f)).mono_measure
        (Measure.restrict_le_self : volume.restrict (Icc 0 T) ≤ volume)
    apply hh.congr
    filter_upwards [ae_restrict_of_ae (test_ae hT (Icc 0 T) measurableSet_Icc measure_Icc_lt_top.ne J f),
      ae_restrict_mem measurableSet_Icc] with t ht htI
    simp only [indicator_of_mem htI] at ht
    exact congrArg (inner ℝ (v t)) ht
  apply hg.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro A hA _hAfin
  let U := A ∩ Icc 0 T
  have hU : MeasurableSet U := hA.inter measurableSet_Icc
  have hfin : volume U ≠ ∞ := (lt_of_le_of_lt (measure_mono inter_subset_right) measure_Icc_lt_top).ne
  have hstrong := (test hT U hU hfin J).continuous.tendsto f |>.comp hq
  have hpair := WeakStrongPairing.tendsto (Eventually.of_forall hb) hw hstrong
  have hzero (n : ℕ) : inner ℝ (u n) (test hT U hU hfin J (q n)) = 0 := by
    rw [inner_test_eq]
    calc
      (∫ t in U, inner ℝ (u n t) (J (ContinuousTimeLpTest.clamped hT (q n) t))) = ∫ _t in U, (0 : ℝ) := by
        apply integral_congr_ae
        apply (ae_restrict_iff' hU).mpr
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (horth n)] with t ht htU
        exact ht htU.2
      _ = 0 := integral_zero _ _
  have hi : inner ℝ v (test hT U hU hfin J f) = 0 := by
    apply (tendsto_nhds_unique hpair ?_)
    change Tendsto (fun n => inner ℝ (u n) (test hT U hU hfin J (q n))) l (𝓝 0)
    simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) l (𝓝 0))
  rw [inner_test_eq] at hi
  change (∫ t in A, g t ∂volume.restrict (Icc 0 T)) = 0
  rw [Measure.restrict_restrict hA]
  exact hi

end
end YangMillsUniqueness.WeakHorizontalLimit
