import YangMillsUniqueness.Analysis.BoundedMultiplierLimit

/-!
# Bounded continuous paths as actual finite-time Bochner fields

The endpoint-clamped paths need not belong to global L2. On a finite
time measure their actual shifts give L2 classes, and continuity and a
uniform bound prove strong convergence as the shift tends to zero.
-/

namespace YangMillsUniqueness.BoundedPathTimeField

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {H J : Type*} [NormedAddCommGroup H] [MeasurableSpace J] (ν : Measure J) [IsFiniteMeasure ν]
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

def field (f : J → H) (hm : StronglyMeasurable f) (M : ℝ) (hb : ∀ t, ‖f t‖ ≤ M) : Lp H 2 ν :=
  (MemLp.of_bound hm.aestronglyMeasurable M (Eventually.of_forall hb)).toLp f

theorem field_ae (f : J → H) (hm : StronglyMeasurable f) (M : ℝ) (hb : ∀ t, ‖f t‖ ≤ M) :
    field ν f hm M hb =ᵐ[ν] f := MemLp.coeFn_toLp _

theorem tendsto_field (f : ℕ → J → H) (f₀ : J → H)
    (hm : ∀ n, StronglyMeasurable (f n)) (hm₀ : StronglyMeasurable f₀) (M : ℝ)
    (hb : ∀ n t, ‖f n t‖ ≤ M) (hb₀ : ∀ t, ‖f₀ t‖ ≤ M)
    (hf : ∀ᵐ t ∂ν, Tendsto (fun n => f n t) atTop (𝓝 (f₀ t))) :
    Tendsto (fun n => field ν (f n) (hm n) M (hb n)) atTop (𝓝 (field ν f₀ hm₀ M hb₀)) := by
  have hmem (n : ℕ) : MemLp (f n) 2 ν := MemLp.of_bound (hm n).aestronglyMeasurable M (Eventually.of_forall (hb n))
  have hmem₀ : MemLp f₀ 2 ν := MemLp.of_bound hm₀.aestronglyMeasurable M (Eventually.of_forall hb₀)
  have hdom : MemLp (fun _ : J => |M|) 2 ν := memLp_const _
  have hraw := BoundedMultiplierLimit.tendsto_l2_of_dominated_ae
    (fun n => (hm n).aestronglyMeasurable) hmem₀ hdom
    (fun n => Eventually.of_forall fun t => by
      simpa only [Real.norm_eq_abs, abs_abs] using (hb n t).trans (le_abs_self M)) hf
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hmem f₀ hmem₀).mpr hraw

end
end YangMillsUniqueness.BoundedPathTimeField
