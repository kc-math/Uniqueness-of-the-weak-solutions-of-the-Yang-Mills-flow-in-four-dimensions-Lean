import YangMillsUniqueness.Analysis.TimeDifferenceQuotient
import YangMillsUniqueness.Model.SmoothTestFunctions
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Actual compact time tests and their strongly convergent forward
finite differences, constructed from the already proved L2 averages. -/
namespace YangMillsUniqueness.TimeTestDifference
noncomputable section
open MeasureTheory Set Filter TimeTranslationAverage
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

theorem translate_ae_of_ae {E : Type*} [NormedAddCommGroup E]
    (q : Lp E 2 (volume : Measure ℝ)) {g : ℝ → E} (hg : q =ᵐ[volume] g) (u : ℝ) :
    translate q u =ᵐ[volume] fun t => g (u+t) :=
  (translate_ae q u).trans ((measurePreserving_add_left volume u).quasiMeasurePreserving.ae hg)

variable {T : ℝ} {η : ℝ → ℝ} (hη : Model.IsTimeTest T η)
include hη

theorem test_memLp : MemLp η 2 (volume : Measure ℝ) :=
  hη.1.continuous.memLp_of_hasCompactSupport hη.2.1

theorem derivative_memLp : MemLp (deriv η) 2 (volume : Measure ℝ) :=
  (hη.1.of_le (by simp) : ContDiff ℝ 1 η).continuous_deriv_one.memLp_of_hasCompactSupport
    hη.2.1.deriv

def derivativeClass : Lp ℝ 2 (volume : Measure ℝ) := (derivative_memLp hη).toLp (deriv η)

def testClass : Lp ℝ 2 (volume : Measure ℝ) := (test_memLp hη).toLp η

theorem testClass_ae : testClass hη =ᵐ[volume] η := MemLp.coeFn_toLp _

theorem derivativeClass_ae : derivativeClass hη =ᵐ[volume] deriv η := MemLp.coeFn_toLp _

theorem primitive (t : ℝ) : η t-η 0 = ∫ u in 0..t, derivativeClass hη u := by
  have h1 : ContDiff ℝ 1 η := hη.1.of_le (by simp)
  rw [intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae (derivativeClass_ae hη))]
  exact (intervalIntegral.integral_deriv_eq_sub (fun _ _ => h1.differentiable_one _)
    (h1.continuous_deriv_one.intervalIntegrable 0 t)).symm

def forward (h : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  translate (average (derivativeClass hη) h) h

theorem tendsto_forward : Tendsto (forward hη) (𝓝[>] (0 : ℝ)) (𝓝 (derivativeClass hη)) := by
  have hc : Continuous (fun p : ℝ × Lp ℝ 2 (volume : Measure ℝ) => DomAddAct.mk p.1 +ᵥ p.2) :=
    (DomAddAct.continuous_mk.comp continuous_fst).vadd continuous_snd
  have hh : Tendsto (fun h : ℝ => (h,average (derivativeClass hη) h)) (𝓝[>] (0 : ℝ))
      (𝓝 (0,derivativeClass hη)) :=
    ((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0)).mono_left
      nhdsWithin_le_nhds).prodMk_nhds (tendsto_average _)
  have hl := (hc.tendsto (0,derivativeClass hη)).comp hh
  change Tendsto (forward hη) (𝓝[>] (0 : ℝ))
    (𝓝 (translate (derivativeClass hη) 0)) at hl
  simpa only [translate_zero] using hl

theorem forward_ae {h : ℝ} (hh : 0<h) :
    forward hη h =ᵐ[volume] fun t => h⁻¹*(η (t+h)-η t) := by
  have ha := TimeDifferenceQuotient.average_ae_difference (derivativeClass hη) (primitive hη) hh
  filter_upwards [translate_ae_of_ae (average (derivativeClass hη) h) ha h] with t ht
  change forward hη h t=_ at ht
  have ht1 : h+t-h=t := by ring
  rw [ht1] at ht
  simpa only [smul_eq_mul,add_comm h t] using ht

theorem forward_eq_difference {h : ℝ} (hh : 0<h) :
    forward hη h=h⁻¹ • (translate (testClass hη) h-testClass hη) := by
  apply Lp.ext
  filter_upwards [forward_ae hη hh,
    Lp.coeFn_smul h⁻¹ (translate (testClass hη) h-testClass hη),
    Lp.coeFn_sub (translate (testClass hη) h) (testClass hη),
    translate_ae_of_ae (testClass hη) (testClass_ae hη) h,testClass_ae hη] with t hf hs hd ht hηt
  rw [hf,hs]
  change h⁻¹*(η (t+h)-η t)=h⁻¹*((translate (testClass hη) h-testClass hη) t)
  rw [hd]
  change h⁻¹*(η (t+h)-η t)=h⁻¹*(translate (testClass hη) h t-testClass hη t)
  rw [ht,hηt,add_comm h t]

end
end YangMillsUniqueness.TimeTestDifference
