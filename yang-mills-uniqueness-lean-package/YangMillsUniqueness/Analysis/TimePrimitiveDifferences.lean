import YangMillsUniqueness.Analysis.ClampedPrimitive
import YangMillsUniqueness.Analysis.TimeDifferenceQuotient

/-!
# Localized actual differences of a Bochner primitive

Restricting the genuine translation average constructs the backward
difference class on any time set. Its L2 norm is bounded by the original
velocity and it converges strongly to the restricted velocity.
-/

namespace YangMillsUniqueness.TimePrimitiveDifferences

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (U : Set ℝ)
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

def quotient (v : Lp H 2 (volume : Measure ℝ)) (h : ℝ) : Lp H 2 (volume.restrict U) :=
  LpToLpRestrictCLM ℝ H ℝ volume 2 U (TimeTranslationAverage.average v h)

theorem norm_quotient_le (v : Lp H 2 (volume : Measure ℝ)) {h : ℝ} (hh : 0 < h) :
    ‖quotient U v h‖ ≤ ‖v‖ :=
  (norm_Lp_toLp_restrict_le U (TimeTranslationAverage.average v h)).trans (TimeTranslationAverage.norm_average_le v hh)

variable [CompleteSpace H]

theorem quotient_ae (v : Lp H 2 (volume : Measure ℝ)) {F : ℝ → H} {F₀ : H}
    (hF : ∀ t, F t-F₀ = ∫ u in 0..t, v u) {h : ℝ} (hh : 0 < h) :
    quotient U v h =ᵐ[volume.restrict U] fun t => h⁻¹ • (F t-F (t-h)) :=
  (LpToLpRestrictCLM_coeFn ℝ U (TimeTranslationAverage.average v h)).trans
    (ae_restrict_of_ae (TimeDifferenceQuotient.average_ae_difference v hF hh))

theorem tendsto_quotient {ι : Type*} {l : Filter ι}
    (v : Lp H 2 (volume : Measure ℝ)) {h : ι → ℝ}
    (hh : ∀ᶠ n in l, 0 < h n) (hlim : Tendsto h l (𝓝 0)) :
    Tendsto (fun n => quotient U v (h n)) l
      (𝓝 (LpToLpRestrictCLM ℝ H ℝ volume 2 U v)) := by
  unfold quotient
  simpa only [Function.comp_def] using
    ((LpToLpRestrictCLM ℝ H ℝ volume 2 U).continuous.tendsto v).comp
      (TimeTranslationAverage.tendsto_average_of_pos v hh hlim)

end
end YangMillsUniqueness.TimePrimitiveDifferences
