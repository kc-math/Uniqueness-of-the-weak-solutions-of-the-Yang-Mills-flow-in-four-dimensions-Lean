import YangMillsUniqueness.Spatial.GlobalCovariantTestDual

/-! A continuous actual L4 connection path and an actual L2 flux time
class construct a genuine L2 time class in the global H1 dual. The time
bound is derived from compactness, not assumed as analytic input. -/

namespace YangMillsUniqueness.CovariantDualTime
noncomputable section
open MeasureTheory Geometry Spatial Set Filter
open GlobalCovariantTestDual WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {T : ℝ} (a : ℝ → GlobalCovariantTestDual.Connection rank)
  (ha : ContinuousOn a (Icc (0 : ℝ) T))
local notation "ν" => volume.restrict (Icc (0 : ℝ) T)

def connectionBound : ℝ := max 0 (Classical.choose (isCompact_Icc.exists_bound_of_continuousOn ha))

theorem connectionBound_nonneg : 0≤connectionBound a ha := le_max_left _ _

theorem norm_connection_le {t : ℝ} (ht : t∈Icc 0 T) : ‖a t‖≤connectionBound a ha :=
  (Classical.choose_spec (isCompact_Icc.exists_bound_of_continuousOn ha) t ht).trans (le_max_right _ _)

def bound : ℝ := 1+2*connectionBound a ha*(SmoothBallSobolev.smoothConstant : ℝ)

theorem bound_nonneg : 0≤bound a ha := by
  have hc := connectionBound_nonneg a ha
  unfold bound
  positivity

theorem norm_rate_le (X : ℝ → Flux rank) {t : ℝ} (ht : t∈Icc 0 T) :
    ‖dualL (a t) (X t)‖≤bound a ha*‖X t‖ := by
  apply (norm_dualL_apply_le _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change 1+2*‖a t‖*(SmoothBallSobolev.smoothConstant : ℝ)≤_
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_connection_le a ha ht) (by norm_num)) (by positivity)) 1

include ha in
theorem rate_memLp (X : ℝ → Flux rank) (hX : MemLp X 2 ν) : MemLp (fun t => dualL (a t) (X t)) 2 ν := by
  have hc : Continuous (fun p : GlobalCovariantTestDual.Connection rank × Flux rank => dualL p.1 p.2) :=
    ((continuous_dualL (rank := rank)).comp continuous_fst).clm_apply continuous_snd
  have hm := hc.comp_aestronglyMeasurable
    ((ha.aestronglyMeasurable measurableSet_Icc).prodMk hX.aestronglyMeasurable)
  apply hX.of_le_mul hm (c := bound a ha)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact norm_rate_le a ha X ht

def rateClass (X : ℝ → Flux rank) (hX : MemLp X 2 ν) : Lp (StrongDual ℝ (H1 rank)) 2 ν :=
  (rate_memLp a ha X hX).toLp (fun t => dualL (a t) (X t))

theorem rateClass_ae (X : ℝ → Flux rank) (hX : MemLp X 2 ν) : rateClass a ha X hX =ᵐ[ν]
    fun t => dualL (a t) (X t) := MemLp.coeFn_toLp _

theorem norm_rateClass_le (X : ℝ → Flux rank) (hX : MemLp X 2 ν) :
    ‖rateClass a ha X hX‖≤bound a ha*‖hX.toLp X‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [rateClass_ae a ha X hX,hX.coeFn_toLp,ae_restrict_mem measurableSet_Icc] with t hr hx ht
  rw [hr,hx]
  exact norm_rate_le a ha X ht

end
end YangMillsUniqueness.CovariantDualTime
