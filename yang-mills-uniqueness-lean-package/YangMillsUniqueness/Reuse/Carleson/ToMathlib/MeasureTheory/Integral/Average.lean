import Mathlib.MeasureTheory.Integral.Average

open MeasureTheory MeasureTheory.Measure Filter Set

open scoped ENNReal

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {s : Set α}

lemma laverage_mono_ae {f g : α → ℝ≥0∞} (h : ∀ᵐ a ∂μ, f a ≤ g a) :
    ⨍⁻ a, f a ∂μ ≤ ⨍⁻ a, g a ∂μ :=
  MeasureTheory.laverage_mono_ae h

@[gcongr only]
lemma setLAverage_mono_ae {f g : α → ℝ≥0∞} (h : ∀ᵐ a ∂μ, f a ≤ g a) :
    ⨍⁻ a in s, f a ∂μ ≤ ⨍⁻ a in s, g a ∂μ :=
  MeasureTheory.setLAverage_mono_ae s h

lemma setLAverage_le_essSup (f : α → ℝ≥0∞) : ⨍⁻ x in s, f x ∂μ ≤ essSup f μ :=
  MeasureTheory.setLAverage_le_essSup s f

lemma laverage_le_essSup (f : α → ℝ≥0∞) : ⨍⁻ x, f x ∂μ ≤ essSup f μ :=
  MeasureTheory.laverage_le_essSup f
