import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Scalar norm measurability from a genuinely joint representative.
No measurability of an Lp-valued choice is assumed. -/
namespace YangMillsUniqueness.JointLpNormMeasurability
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure Y) [SFinite μ] {p : ℝ≥0∞}

theorem measurable_norm (hp0 : p≠0) (hpTop : p≠∞)
    (F : X→Lp E p μ) (f : X→Y→E)
    (hf : StronglyMeasurable (Function.uncurry f)) (hF : ∀ t,F t =ᵐ[μ] f t) :
    Measurable (fun t=>‖F t‖) := by
  have hi : Measurable (fun t=>∫⁻ y,‖f t y‖ₑ^p.toReal ∂μ) :=
    (hf.measurable.enorm.pow_const p.toReal).lintegral_prod_right
  have hn : Measurable (fun t=>((∫⁻ y,‖f t y‖ₑ^p.toReal ∂μ)^(1/p.toReal)).toReal) :=
    (hi.pow_const (1/p.toReal)).ennreal_toReal
  convert hn using 1
  funext t
  rw [Lp.norm_def,eLpNorm_congr_ae (hF t),eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpTop
    ((Lp.memLp (F t)).aestronglyMeasurable.congr (hF t))]

end
end YangMillsUniqueness.JointLpNormMeasurability
