import YangMillsUniqueness.Analysis.TimeTranslationAverage
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convolution

/-!
# Actual L2 time difference quotients of Bochner primitives

Fubini identifies the L2 translation average with the literal backward
difference quotient of the same primitive. Strong convergence and the
contraction bound therefore apply to the actual path values, including
clamped paths whose values themselves need not be globally L2 in time.
-/

namespace YangMillsUniqueness.TimeDifferenceQuotient

noncomputable section
open MeasureTheory Filter Set TimeTranslationAverage
open scoped ENNReal Topology Pointwise Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

def kernel (h : ℝ) : ℝ → ℝ := (Ioc 0 h).indicator (fun _ => h⁻¹)

theorem kernel_integrable (h : ℝ) : Integrable (kernel h) volume :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

section IntegralMap
variable [CompleteSpace H]

def setIntegralL (s : Set ℝ) (hs : MeasurableSet s) (hm : volume s ≠ ∞) :
    Lp H 2 (volume : Measure ℝ) →L[ℝ] H :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing volume 2 2 (indicatorConstLp 2 hs hm (1 : ℝ))

theorem setIntegralL_apply (s : Set ℝ) (hs : MeasurableSet s) (hm : volume s ≠ ∞)
    (q : Lp H 2 (volume : Measure ℝ)) : setIntegralL s hs hm q = ∫ t in s, q t := by
  rw [setIntegralL, ContinuousLinearMap.lpPairing_eq_integral, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := hs) (hμs := hm) (c := (1 : ℝ))] with t ht
  rw [ContinuousLinearMap.lsmul_apply, ht]
  by_cases htS : t ∈ s <;> simp [htS]

end IntegralMap

theorem average_eq_kernel (q : Lp H 2 (volume : Measure ℝ)) {h : ℝ} (hh : 0 < h) :
    average q h = ∫ u, kernel h u • translate q (-u) := by
  rw [average, intervalIntegral.integral_of_le hh.le, ← integral_smul, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact Eventually.of_forall fun u => by by_cases hu : u ∈ Ioc 0 h <;> simp [kernel, hu]

theorem kernel_orbit_integrable (q : Lp H 2 (volume : Measure ℝ)) (h : ℝ) :
    Integrable (fun u => kernel h u • translate q (-u)) volume := by
  have hc : Continuous (fun u : ℝ => h⁻¹ • translate q (-u)) :=
    by
      convert (continuous_const (y := h⁻¹)).smul ((continuous_translate q).comp continuous_neg) using 1
      funext u
      rfl
  have hi : IntegrableOn (fun u : ℝ => h⁻¹ • translate q (-u)) (Ioc 0 h) volume :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  apply (hi.integrable_indicator measurableSet_Ioc).congr
  exact Eventually.of_forall fun u => by by_cases hu : u ∈ Ioc 0 h <;> simp [kernel, hu]

theorem integrable_raw_on_compact (q : Lp H 2 (volume : Measure ℝ)) (h : ℝ)
    {s : Set ℝ} (hs : IsCompact s) :
    Integrable (fun p : ℝ × ℝ => kernel h p.2 • q (p.1-p.2)) ((volume.restrict s).prod volume) := by
  let K : Set ℝ := s-Icc 0 h
  have hK : IsCompact K := by simpa only [K, sub_eq_add_neg] using hs.add isCompact_Icc.neg
  have hqK : Integrable (K.indicator q) volume :=
    ((Lp.memLp q).locallyIntegrable (by norm_num)).integrableOn_isCompact hK
      |>.integrable_indicator hK.measurableSet
  have hi : Integrable (fun p : ℝ × ℝ => kernel h p.2 • K.indicator q (p.1-p.2)) (volume.prod volume) :=
    (kernel_integrable h).convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hqK
  rw [Measure.restrict_prod_eq_prod_univ]
  apply hi.restrict.congr
  filter_upwards [self_mem_ae_restrict (hs.measurableSet.prod MeasurableSet.univ)] with p hp
  by_cases hk : kernel h p.2 = 0
  · simp only [hk, zero_smul]
  · have hu : p.2 ∈ Ioc 0 h := by
      by_contra hn
      exact hk (indicator_of_notMem hn _)
    rw [indicator_of_mem]
    exact Set.sub_mem_sub hp.1 ⟨hu.1.le, hu.2⟩

variable [CompleteSpace H]

theorem setIntegral_average (q : Lp H 2 (volume : Measure ℝ)) {h : ℝ} (hh : 0 < h)
    {s : Set ℝ} (hs : IsCompact s) :
    (∫ t in s, average q h t) = ∫ t in s, ∫ u, kernel h u • q (t-u) := by
  let L : Lp H 2 (volume : Measure ℝ) →L[ℝ] H := setIntegralL s hs.measurableSet hs.measure_lt_top.ne
  have hL (w : Lp H 2 (volume : Measure ℝ)) : L w = ∫ t in s, w t := setIntegralL_apply s hs.measurableSet hs.measure_lt_top.ne w
  calc
    _ = L (average q h) := (hL _).symm
    _ = ∫ u, L (kernel h u • translate q (-u)) := by
      rw [average_eq_kernel q hh, ← L.integral_comp_comm (kernel_orbit_integrable q h)]
    _ = ∫ u, ∫ t in s, kernel h u • q (t-u) := by
      apply integral_congr_ae
      filter_upwards with u
      rw [map_smul, hL, ← integral_smul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (translate_ae q (-u))] with t ht
      rw [ht]
      congr 2
      abel
    _ = _ := (integral_integral_swap (integrable_raw_on_compact q h hs)).symm

omit [CompleteSpace H] in
theorem primitive_increment (q : Lp H 2 (volume : Measure ℝ)) {F : ℝ → H} {F₀ : H}
    (hF : ∀ t, F t-F₀ = ∫ u in 0..t, q u) (a b : ℝ) : F b-F a = ∫ u in a..b, q u := by
  have hi (x y : ℝ) : IntervalIntegrable q volume x y :=
    intervalIntegrable_iff.mpr
      ((((Lp.memLp q).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  rw [← intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a), ← hF b, ← hF a]
  abel

omit [CompleteSpace H] in
theorem continuous_primitive (q : Lp H 2 (volume : Measure ℝ)) {F : ℝ → H} {F₀ : H}
    (hF : ∀ t, F t-F₀ = ∫ u in 0..t, q u) : Continuous F := by
  have hi (x y : ℝ) : IntervalIntegrable q volume x y :=
    intervalIntegrable_iff.mpr
      ((((Lp.memLp q).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  apply (continuous_const.add (intervalIntegral.continuous_primitive hi 0)).congr
  intro t
  exact ((eq_add_of_sub_eq (hF t)).trans (add_comm _ _)).symm

omit [CompleteSpace H] in
theorem kernel_primitive (q : Lp H 2 (volume : Measure ℝ)) {F : ℝ → H} {F₀ : H}
    (hF : ∀ t, F t-F₀ = ∫ u in 0..t, q u) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    (∫ u, kernel h u • q (t-u)) = h⁻¹ • (F t-F (t-h)) := by
  calc
    _ = ∫ u, (Ioc 0 h).indicator (fun u => h⁻¹ • q (t-u)) u := by
      apply integral_congr_ae
      exact Eventually.of_forall fun u => by by_cases hu : u ∈ Ioc 0 h <;> simp [kernel, hu]
    _ = h⁻¹ • ∫ u in 0..h, q (t-u) := by
      rw [integral_indicator measurableSet_Ioc, integral_smul, ← intervalIntegral.integral_of_le hh.le]
    _ = _ := by rw [intervalIntegral.integral_comp_sub_left, sub_zero, primitive_increment q hF (t-h) t]

theorem average_ae_difference (q : Lp H 2 (volume : Measure ℝ)) {F : ℝ → H} {F₀ : H}
    (hF : ∀ t, F t-F₀ = ∫ u in 0..t, q u) {h : ℝ} (hh : 0 < h) :
    average q h =ᵐ[volume] fun t => h⁻¹ • (F t-F (t-h)) := by
  let f : ℝ → H := fun t => h⁻¹ • (F t-F (t-h))
  have hFc := continuous_primitive q hF
  have hfc : Continuous f := continuous_const.smul (hFc.sub (hFc.comp (continuous_id.sub continuous_const)))
  have hi : LocallyIntegrable (fun t => average q h t-f t) volume :=
    ((Lp.memLp (average q h)).locallyIntegrable (by norm_num)).sub hfc.locallyIntegrable
  rw [← sub_ae_eq_zero]
  apply ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' hi
  intro s hs
  rw [integral_sub (((Lp.memLp (average q h)).locallyIntegrable (by norm_num)).integrableOn_isCompact hs)
    (hfc.continuousOn.integrableOn_compact hs), sub_eq_zero, setIntegral_average q hh hs]
  exact integral_congr_ae (Eventually.of_forall fun t => kernel_primitive q hF hh t)

end
end YangMillsUniqueness.TimeDifferenceQuotient
