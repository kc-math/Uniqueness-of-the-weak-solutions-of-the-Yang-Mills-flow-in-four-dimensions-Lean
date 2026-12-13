import Mathlib.MeasureTheory.Function.L2Space

/-! Exact squared-norm energies of genuine Bochner L2 classes and
their actual almost-everywhere representatives. These identities keep
the time integral tied to the SAME constructed class. -/

namespace YangMillsUniqueness.BochnerL2Energy
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure X}

theorem norm_sq_eq_integral (q : Lp H 2 μ) : ‖q‖^2=∫ x,‖q x‖^2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem integral_eq_norm_sq (q : Lp H 2 μ) (f : X → H) (he : q =ᵐ[μ] f) :
    (∫ x,‖f x‖^2 ∂μ)=‖q‖^2 := by
  rw [norm_sq_eq_integral]
  exact integral_congr_ae (he.mono (fun _ hx => congrArg (fun z : H => ‖z‖^2) hx.symm))

omit [InnerProductSpace ℝ H] in
theorem integrable_norm_sq (q : Lp H 2 μ) (f : X → H) (he : q =ᵐ[μ] f) :
    Integrable (fun x => ‖f x‖^2) μ :=
  ((MemLp.ae_eq he (Lp.memLp q)).norm).integrable_sq

theorem norm_sq_le_of_ae_le (q : Lp H 2 μ) (f : X → H) (he : q =ᵐ[μ] f)
    (R : X → ℝ) (hR : Integrable R μ) (hb : ∀ᵐ x ∂μ,‖f x‖^2≤R x) :
    ‖q‖^2≤∫ x,R x ∂μ := by
  rw [←integral_eq_norm_sq q f he]
  exact integral_mono_ae (integrable_norm_sq q f he) hR hb

end
end YangMillsUniqueness.BochnerL2Energy
