import YangMillsUniqueness.Reuse.LpCurvature
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Critical four-dimensional curvature approximation and traces

This file uses the reused, proved Holder bracket rather than a presumed
continuity of curvature. The coefficient input is in L4 and the first
spatial derivative array is in L2. It proves initial curvature traces and
strong L2-in-time curvature convergence from strong L2-in-time convergence
of these data and a uniform L4 coefficient bound.

Identifying the derivative array with the weak derivative, obtaining the
Sobolev embedding and the time compactness estimates are separate tasks.
The finite-array norm is the existing Pi norm, not a Riemannian L2 norm.
-/

namespace YangMillsUniqueness

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal
open Reuse

namespace CurvatureApproximation

set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 2

variable {X V : Type*} [MeasurableSpace X] [NormedRing V] [InnerProductSpace ℝ V]

local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
  convert LpCommutator.holderTriple_double 2 using 1 <;> norm_num
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

abbrev Coefficients (μ : Measure X) := Lp (Fin 4 → V) 4 μ
abbrev FirstDerivativeData (μ : Measure X) := Lp (Fin 4 → Fin 4 → V) 2 μ

/-- The critical curvature polynomial on genuine integral classes. -/
def curvature (μ : Measure X) (A : Coefficients (V := V) μ)
    (D : FirstDerivativeData (V := V) μ) : FirstDerivativeData (V := V) μ :=
  LpCurvature.curvatureOfJets μ 4 2 A D

/-- The actual representative formula holds almost everywhere. -/
theorem curvature_ae (μ : Measure X) (A : Coefficients (V := V) μ)
    (D : FirstDerivativeData (V := V) μ) :
    curvature μ A D =ᵐ[μ] fun x i j => D x i j - D x j i + ⁅A x i, A x j⁆ :=
  LpCurvature.coeFn_curvatureOfJets μ 4 2 A D

theorem continuous_curvature (μ : Measure X) :
    Continuous (fun z : Coefficients (V := V) μ × FirstDerivativeData (V := V) μ =>
      curvature μ z.1 z.2) :=
  (LpCurvature.contDiff_curvatureOfJets μ 4 2).continuous

/-- The initial trace follows from the critical coefficient and derivative
traces; it is not an independently postulated curvature trace. -/
theorem curvature_trace {α : Type*} {l : Filter α} (μ : Measure X)
    (A : α → Coefficients (V := V) μ) (D : α → FirstDerivativeData (V := V) μ)
    (A₀ : Coefficients (V := V) μ) (D₀ : FirstDerivativeData (V := V) μ)
    (hA : Tendsto A l (𝓝 A₀)) (hD : Tendsto D l (𝓝 D₀)) :
    Tendsto (fun t => curvature μ (A t) (D t)) l (𝓝 (curvature μ A₀ D₀)) :=
  by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact LpCurvature.norm_curvatureOfJets_sub_tendsto_zero μ 4 2 A A₀ D D₀
    (tendsto_iff_norm_sub_tendsto_zero.mp hA)
    (tendsto_iff_norm_sub_tendsto_zero.mp hD)

/-- For two approximations with the same coefficient and derivative trace,
the L2 discrepancy of the coordinate curvature polynomial tends to zero. -/
theorem common_trace_curvature_error {α : Type*} {l : Filter α} (μ : Measure X)
    (A B : α → Coefficients (V := V) μ) (D E : α → FirstDerivativeData (V := V) μ)
    (A₀ : Coefficients (V := V) μ) (D₀ : FirstDerivativeData (V := V) μ)
    (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 A₀))
    (hD : Tendsto D l (𝓝 D₀)) (hE : Tendsto E l (𝓝 D₀)) :
    Tendsto (fun t => ‖curvature μ (A t) (D t) - curvature μ (B t) (E t)‖ ^ 2)
      l (𝓝 0) := by
  have h := ((curvature_trace μ A D A₀ D₀ hA hD).sub
    (curvature_trace μ B E A₀ D₀ hB hE)).norm.pow 2
  simpa using h

/-- Quantitative L2 spatial curvature bound with a common L4 bound. -/
theorem curvature_error_sq_le (μ : Measure X)
    (A B : Coefficients (V := V) μ) (D E : FirstDerivativeData (V := V) μ)
    {M : ℝ} (hM : 0 ≤ M) (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) :
    ‖curvature μ A D - curvature μ B E‖ ^ 2 ≤
      8 * ‖D - E‖ ^ 2 + 32 * M ^ 2 * ‖A - B‖ ^ 2 := by
  have h := LpCurvature.norm_curvatureOfJets_sub_le μ 4 2 A B D E
  change ‖curvature μ A D - curvature μ B E‖ ≤ _ at h
  have hlin : ‖curvature μ A D - curvature μ B E‖ ≤
      2 * ‖D - E‖ + 4 * M * ‖A - B‖ := by
    nlinarith [norm_nonneg (A - B)]
  have hn := norm_nonneg (curvature μ A D - curvature μ B E)
  have hd := norm_nonneg (D - E)
  have ha := norm_nonneg (A - B)
  have hs := sq_nonneg (2 * ‖D - E‖ - 4 * M * ‖A - B‖)
  nlinarith [sq_le_sq₀ hn (by positivity : 0 ≤ 2 * ‖D - E‖ + 4 * M * ‖A - B‖) |>.mpr hlin]

/-- Actual time integral estimate. The L2 assumptions concern the two
input differences, not the curvature difference to be proved integrable. -/
theorem integrated_curvature_error_le
    {T : Type*} [MeasurableSpace T] (μ : Measure X) (ν : Measure T)
    (A B : T → Coefficients (V := V) μ) (D E : T → FirstDerivativeData (V := V) μ)
    (hA : AEStronglyMeasurable A ν) (hB : AEStronglyMeasurable B ν)
    (hD : AEStronglyMeasurable D ν) (hE : AEStronglyMeasurable E ν)
    (hAB : MemLp (fun t => A t - B t) 2 ν)
    (hDE : MemLp (fun t => D t - E t) 2 ν)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ t ∂ν, ‖A t‖ ≤ M ∧ ‖B t‖ ≤ M) :
    Integrable (fun t => ‖curvature μ (A t) (D t) - curvature μ (B t) (E t)‖ ^ 2) ν ∧
    (∫ t, ‖curvature μ (A t) (D t) - curvature μ (B t) (E t)‖ ^ 2 ∂ν) ≤
      8 * (∫ t, ‖D t - E t‖ ^ 2 ∂ν) + 32 * M ^ 2 * (∫ t, ‖A t - B t‖ ^ 2 ∂ν) := by
  have hABi : Integrable (fun t => ‖A t - B t‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hAB.aestronglyMeasurable).mp hAB
  have hDEi : Integrable (fun t => ‖D t - E t‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hDE.aestronglyMeasurable).mp hDE
  have hFi := ((continuous_curvature μ).comp_aestronglyMeasurable (hA.prodMk hD)).sub
    ((continuous_curvature μ).comp_aestronglyMeasurable (hB.prodMk hE))
  have hmajor : Integrable (fun t => 8 * ‖D t - E t‖ ^ 2 + 32 * M ^ 2 * ‖A t - B t‖ ^ 2) ν :=
    (hDEi.const_mul 8).add (hABi.const_mul (32 * M ^ 2))
  have hpoint : ∀ᵐ t ∂ν,
      ‖curvature μ (A t) (D t) - curvature μ (B t) (E t)‖ ^ 2 ≤
        8 * ‖D t - E t‖ ^ 2 + 32 * M ^ 2 * ‖A t - B t‖ ^ 2 := by
    filter_upwards [hbound] with t ht
    exact curvature_error_sq_le μ (A t) (B t) (D t) (E t) hM ht.1 ht.2
  have hcurv : Integrable
      (fun t => ‖curvature μ (A t) (D t) - curvature μ (B t) (E t)‖ ^ 2) ν := by
    apply hmajor.mono' (hFi.norm.pow 2)
    filter_upwards [hpoint] with t ht
    change |‖curvature μ (A t) (D t) - curvature μ (B t) (E t)‖ ^ 2| ≤ _
    rwa [abs_of_nonneg (sq_nonneg _)]
  refine ⟨hcurv, ?_⟩
  have h := integral_mono_ae hcurv hmajor hpoint
  simpa only [integral_add (hDEi.const_mul 8) (hABi.const_mul (32 * M ^ 2)),
    integral_const_mul] using h

/-- Strong time-space curvature convergence derived from the preceding
integrated estimate. This is the nonlinear passage needed after compactness. -/
theorem spacetime_curvature_error_tendsto_zero
    {T α : Type*} [MeasurableSpace T] {l : Filter α}
    (μ : Measure X) (ν : Measure T)
    (A : α → T → Coefficients (V := V) μ) (B : T → Coefficients (V := V) μ)
    (D : α → T → FirstDerivativeData (V := V) μ) (E : T → FirstDerivativeData (V := V) μ)
    (hA : ∀ n, AEStronglyMeasurable (A n) ν) (hB : AEStronglyMeasurable B ν)
    (hD : ∀ n, AEStronglyMeasurable (D n) ν) (hE : AEStronglyMeasurable E ν)
    (hAB : ∀ n, MemLp (fun t => A n t - B t) 2 ν)
    (hDE : ∀ n, MemLp (fun t => D n t - E t) 2 ν)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ n, ∀ᵐ t ∂ν, ‖A n t‖ ≤ M ∧ ‖B t‖ ≤ M)
    (hlimA : Tendsto (fun n => ∫ t, ‖A n t - B t‖ ^ 2 ∂ν) l (𝓝 0))
    (hlimD : Tendsto (fun n => ∫ t, ‖D n t - E t‖ ^ 2 ∂ν) l (𝓝 0)) :
    Tendsto (fun n => ∫ t, ‖curvature μ (A n t) (D n t) - curvature μ (B t) (E t)‖ ^ 2 ∂ν)
      l (𝓝 0) := by
  have hmajor := (hlimD.const_mul 8).add (hlimA.const_mul (32 * M ^ 2))
  simp only [mul_zero, add_zero] at hmajor
  apply squeeze_zero (fun n => integral_nonneg (fun t => sq_nonneg _)) ?_ hmajor
  intro n
  exact (integrated_curvature_error_le μ ν (A n) B (D n) E
    (hA n) hB (hD n) hE (hAB n) (hDE n) hM (hbound n)).2

end CurvatureApproximation

end

end YangMillsUniqueness
