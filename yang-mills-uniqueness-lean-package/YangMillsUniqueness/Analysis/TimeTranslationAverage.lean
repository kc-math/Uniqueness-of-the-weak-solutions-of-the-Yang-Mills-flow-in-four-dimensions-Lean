import YangMillsUniqueness.Analysis.WeakTimeDerivative
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Genuine time-translation averages in Bochner L2

Backward averages of actual translated L2 classes are contractions and
converge strongly to the original field. These will represent the actual
backward difference quotients of a Bochner primitive.
-/

namespace YangMillsUniqueness.TimeTranslationAverage

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Pointwise
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
variable {H : Type*} [NormedAddCommGroup H]

def translate (q : Lp H 2 (volume : Measure ℝ)) (u : ℝ) : Lp H 2 (volume : Measure ℝ) := DomAddAct.mk u +ᵥ q

theorem translate_ae (q : Lp H 2 (volume : Measure ℝ)) (u : ℝ) :
    translate q u =ᵐ[volume] fun t => q (u+t) := DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk u) q

theorem norm_translate (q : Lp H 2 (volume : Measure ℝ)) (u : ℝ) : ‖translate q u‖ = ‖q‖ :=
  DomAddAct.norm_vadd_Lp _ _

theorem translate_zero (q : Lp H 2 (volume : Measure ℝ)) : translate q 0 = q := by simp [translate]

theorem continuous_translate (q : Lp H 2 (volume : Measure ℝ)) : Continuous (translate q) :=
  DomAddAct.continuous_mk.vadd continuous_const

variable [NormedSpace ℝ H]

def average (q : Lp H 2 (volume : Measure ℝ)) (h : ℝ) : Lp H 2 (volume : Measure ℝ) :=
  h⁻¹ • ∫ u in 0..h, translate q (-u)

theorem norm_average_le (q : Lp H 2 (volume : Measure ℝ)) {h : ℝ} (hh : 0 < h) : ‖average q h‖ ≤ ‖q‖ := by
  have hb : ‖∫ u in 0..h, translate q (-u)‖ ≤ ‖q‖*|h| := by
    simpa only [sub_zero] using (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := h) (f := fun u => translate q (-u)) (fun _ _ => (norm_translate q _).le))
  rw [average, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
  calc
    h⁻¹*‖∫ u in 0..h, translate q (-u)‖ ≤ h⁻¹*(‖q‖*h) := by
      simpa only [abs_of_pos hh] using mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hh.le)
    _ = ‖q‖ := by field_simp

variable [CompleteSpace H]

theorem tendsto_average (q : Lp H 2 (volume : Measure ℝ)) :
    Tendsto (average q) (𝓝[>] (0 : ℝ)) (𝓝 q) := by
  unfold average
  have hc : Continuous (fun u : ℝ => translate q (-u)) := (continuous_translate q).comp continuous_neg
  have hd := (hc.integral_hasStrictDerivAt 0 0).hasDerivAt
  have hh := hd.tendsto_slope_zero_right
  simpa only [zero_add, neg_zero, translate_zero, intervalIntegral.integral_same, sub_zero] using hh

theorem tendsto_average_of_pos {ι : Type*} {l : Filter ι} (q : Lp H 2 (volume : Measure ℝ))
    {h : ι → ℝ} (hh : ∀ᶠ n in l, 0 < h n) (hlim : Tendsto h l (𝓝 0)) :
    Tendsto (fun n => average q (h n)) l (𝓝 q) :=
  (tendsto_average q).comp (tendsto_nhdsWithin_iff.mpr ⟨hlim, hh⟩)

end
end YangMillsUniqueness.TimeTranslationAverage
