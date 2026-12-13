import YangMillsUniqueness.Analysis.L2ZeroExtension
import YangMillsUniqueness.Analysis.ContinuousTimeLpTest

/-!
# Endpoint clamping preserves the actual Bochner primitive

A path on a closed interval is extended by its endpoint values. Cutting
its given L2 velocity to that interval gives its genuine primitive on the
whole real line, with no larger L2 norm. Backward differences may therefore
be taken at both endpoints without a new trace or extension assumption.
-/

namespace YangMillsUniqueness.ClampedPrimitive

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def cut (T : ℝ) (v : Lp H 2 (volume : Measure ℝ)) : Lp H 2 (volume : Measure ℝ) :=
  L2ZeroExtension.extend volume (Icc 0 T) measurableSet_Icc
    (LpToLpRestrictCLM ℝ H ℝ volume 2 (Icc 0 T) v)

theorem cut_ae (T : ℝ) (v : Lp H 2 (volume : Measure ℝ)) : cut T v =ᵐ[volume] (Icc 0 T).indicator v := by
  have hr := (ae_restrict_iff' measurableSet_Icc).mp (LpToLpRestrictCLM_coeFn ℝ (Icc 0 T) v)
  filter_upwards [L2ZeroExtension.extend_ae volume (Icc 0 T) measurableSet_Icc
    (LpToLpRestrictCLM ℝ H ℝ volume 2 (Icc 0 T) v), hr] with t he ht
  change cut T v t = _ at he
  rw [he]
  by_cases htI : t ∈ Icc 0 T
  · rw [indicator_of_mem htI, indicator_of_mem htI, ht htI]
  · rw [indicator_of_notMem htI, indicator_of_notMem htI]

theorem norm_cut_le (T : ℝ) (v : Lp H 2 (volume : Measure ℝ)) : ‖cut T v‖ ≤ ‖v‖ := by
  rw [cut, L2ZeroExtension.norm_extend]
  exact norm_Lp_toLp_restrict_le (Icc 0 T) v

theorem integral_cut_of_mem {T : ℝ} (v : Lp H 2 (volume : Measure ℝ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ u in 0..t, cut T v u) = ∫ u in 0..t, v u := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [cut_ae T v] with u hu huI
  rw [uIoc_of_le ht.1] at huI
  rw [hu]
  exact indicator_of_mem (show u ∈ Icc 0 T from ⟨huI.1.le, huI.2.trans ht.2⟩) v

theorem integral_cut_before {T : ℝ} (v : Lp H 2 (volume : Measure ℝ)) {t : ℝ} (ht : t ≤ 0) :
    (∫ u in 0..t, cut T v u) = 0 := by
  apply intervalIntegral.integral_zero_ae
  have hn : ∀ᵐ (u : ℝ) ∂volume, u ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not, ofPred_eq_eq_singleton] using (measure_singleton (μ := (volume : Measure ℝ)) (0 : ℝ))
  filter_upwards [cut_ae T v, hn] with u hu hne huI
  rw [uIoc_of_ge ht] at huI
  rw [hu]
  apply indicator_of_notMem
  intro hI
  exact hne (by linarith [hI.1, huI.2])

theorem integral_cut_after {T : ℝ} (v : Lp H 2 (volume : Measure ℝ)) {t : ℝ} (ht : T ≤ t) :
    (∫ u in 0..t, cut T v u) = ∫ u in 0..T, cut T v u := by
  have hz : (∫ u in T..t, cut T v u) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards [cut_ae T v] with u hu huI
    rw [uIoc_of_le ht] at huI
    rw [hu]
    apply indicator_of_notMem
    intro hI
    exact (not_lt_of_ge hI.2) huI.1
  have hi (a b : ℝ) : IntervalIntegrable (cut T v) volume a b :=
    intervalIntegrable_iff.mpr
      ((((Lp.memLp (cut T v)).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have he := intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T t)
  rw [hz, add_zero] at he
  exact he.symm

theorem primitive {T : ℝ} (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, H))
    (v : Lp H 2 (volume : Measure ℝ))
    (hF : ∀ t : Icc (0 : ℝ) T, f t-f ⟨0, le_rfl, hT⟩ = ∫ u in 0..(t : ℝ), v u)
    (t : ℝ) : ContinuousTimeLpTest.clamped hT f t-f ⟨0, le_rfl, hT⟩ = ∫ u in 0..t, cut T v u := by
  by_cases ht₀ : t ≤ 0
  · rw [ContinuousTimeLpTest.clamped, projIcc_of_le_left hT ht₀, sub_self, integral_cut_before v ht₀]
  · by_cases htT : T ≤ t
    · rw [ContinuousTimeLpTest.clamped, projIcc_of_right_le hT htT, integral_cut_after v htT,
        integral_cut_of_mem v (show T ∈ Icc 0 T from ⟨hT, le_rfl⟩)]
      exact hF ⟨T, hT, le_rfl⟩
    · have htI : t ∈ Icc 0 T := ⟨(lt_of_not_ge ht₀).le, (lt_of_not_ge htT).le⟩
      rw [ContinuousTimeLpTest.clamped, projIcc_of_mem hT htI, integral_cut_of_mem v htI]
      exact hF ⟨t, htI⟩

end
end YangMillsUniqueness.ClampedPrimitive
