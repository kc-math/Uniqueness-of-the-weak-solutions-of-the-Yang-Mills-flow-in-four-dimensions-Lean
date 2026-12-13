import YangMillsUniqueness.Analysis.SpatialCriticalPathMeasurability
import Mathlib.MeasureTheory.Function.L2Space

/-! Actual continuous finite-time paths multiply genuine L2 time fields
through a bounded bilinear map. Compactness constructs the required bound;
neither an L2 class for a globally clamped path nor a bound is presumed. -/
namespace YangMillsUniqueness.CompactTimeBilinear
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {T : ℝ} (a : ℝ → E) (ha : ContinuousOn a (Icc (0 : ℝ) T))

def pathBound : ℝ := max 0 (Classical.choose (isCompact_Icc.exists_bound_of_continuousOn ha))

omit [NormedSpace ℝ E] in
theorem pathBound_nonneg : 0≤pathBound a ha := le_max_left _ _

omit [NormedSpace ℝ E] in
theorem norm_path_le {t : ℝ} (ht : t∈Icc 0 T) : ‖a t‖≤pathBound a ha :=
  (Classical.choose_spec (isCompact_Icc.exists_bound_of_continuousOn ha) t ht).trans (le_max_right _ _)

include ha in
theorem memLp (B : E →L[ℝ] F →L[ℝ] H) (X : ℝ → F)
    (hX : MemLp X 2 (volume.restrict (Icc (0 : ℝ) T))) :
    MemLp (fun t => B (a t) (X t)) 2 (volume.restrict (Icc (0 : ℝ) T)) := by
  have hc : Continuous (fun p : E×F => B p.1 p.2) :=
    (B.continuous.comp continuous_fst).clm_apply continuous_snd
  have hm := hc.comp_aestronglyMeasurable
    ((ha.aestronglyMeasurable measurableSet_Icc).prodMk hX.aestronglyMeasurable)
  apply hX.of_le_mul hm (c := ‖B‖*pathBound a ha)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (B.le_opNorm₂ (a t) (X t)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_path_le a ha ht) (norm_nonneg B)) (norm_nonneg _))

omit [NormedSpace ℝ E] in
theorem continuous_memLp {T : ℝ} (a : ℝ → E) (ha : Continuous a) :
    MemLp a 2 (volume.restrict (Icc (0 : ℝ) T)) :=
  MemLp.of_bound ha.stronglyMeasurable.aestronglyMeasurable (pathBound a ha.continuousOn)
    ((ae_restrict_mem measurableSet_Icc).mono (fun _ ht => norm_path_le a ha.continuousOn ht))

theorem inner_integrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℝ} (X Y : ℝ → E)
    (hX : MemLp X 2 (volume.restrict (Icc (0 : ℝ) T)))
    (hY : MemLp Y 2 (volume.restrict (Icc (0 : ℝ) T))) :
    IntegrableOn (fun t => inner ℝ (X t) (Y t)) (Icc 0 T) := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hX.toLp X) (hY.toLp Y)).congr
  filter_upwards [hX.coeFn_toLp,hY.coeFn_toLp] with t hx hy
  rw [hx,hy]

end
end YangMillsUniqueness.CompactTimeBilinear
