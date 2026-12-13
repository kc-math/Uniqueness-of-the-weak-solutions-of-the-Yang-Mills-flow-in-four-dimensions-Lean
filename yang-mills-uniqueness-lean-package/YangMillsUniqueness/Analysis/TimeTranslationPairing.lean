import YangMillsUniqueness.Analysis.TimeDifferenceQuotient
import Mathlib.MeasureTheory.Group.Integral

/-! Actual translation duality for the scalar L2 time pairing and the
exact transfer of backward differences to forward test differences. -/
namespace YangMillsUniqueness.TimeTranslationPairing
noncomputable section
open MeasureTheory Filter Set TimeTranslationAverage
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

def pairing : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing volume 2 2

theorem pairing_eq_integral (q z : Lp ℝ 2 (volume : Measure ℝ)) :
    pairing q z=∫ t,q t*z t := ContinuousLinearMap.lpPairing_eq_integral _ q z

theorem pairing_comm (q z : Lp ℝ 2 (volume : Measure ℝ)) : pairing q z=pairing z q := by
  rw [pairing_eq_integral,pairing_eq_integral]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem translate_duality (q z : Lp ℝ 2 (volume : Measure ℝ)) (h : ℝ) :
    pairing q (translate z (-h))=pairing (translate q h) z := by
  rw [pairing_eq_integral,pairing_eq_integral]
  calc
    _ = ∫ t,q t*z (-h+t) := by
      apply integral_congr_ae
      filter_upwards [translate_ae z (-h)] with t ht
      rw [ht]
    _ = ∫ t,q (h+t)*z t := by
      have hi := integral_add_left_eq_self (μ := (volume : Measure ℝ))
        (fun t => q (h+t)*z t) (-h)
      simpa only [add_neg_cancel_left] using hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [translate_ae q h] with t ht
      rw [ht]

theorem difference_duality (q z : Lp ℝ 2 (volume : Measure ℝ)) (h : ℝ) :
    pairing q (h⁻¹ • (z-translate z (-h))) =
      -(pairing z (h⁻¹ • (translate q h-q))) := by
  simp only [map_smul,map_sub,smul_eq_mul]
  rw [translate_duality,pairing_comm q z,pairing_comm (translate q h) z]
  ring

end
end YangMillsUniqueness.TimeTranslationPairing
