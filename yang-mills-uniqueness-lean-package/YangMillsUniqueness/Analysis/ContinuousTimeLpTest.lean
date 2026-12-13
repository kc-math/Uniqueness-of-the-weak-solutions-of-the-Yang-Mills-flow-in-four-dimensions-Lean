import YangMillsUniqueness.Analysis.WeakStrongPairing
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Actual L2 time tests from continuous interval paths

Clamp a continuous path to its endpoint values and restrict it to any
measurable finite-volume time set. This is a constructed bounded linear
map from the uniform path norm to global L2, so uniform path convergence
supplies the strong tests needed by the retained weak velocity limit.
-/

namespace YangMillsUniqueness.ContinuousTimeLpTest

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H]
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {T : ℝ} (hT : 0 ≤ T) (U : Set ℝ) (hU : MeasurableSet U) (hfin : volume U ≠ ∞)

def clamped (f : C(Icc (0 : ℝ) T, H)) : ℝ → H := fun t => f (projIcc 0 T hT t)

theorem continuous_clamped (f : C(Icc (0 : ℝ) T, H)) : Continuous (clamped hT f) :=
  f.continuous.comp continuous_projIcc

include hU hfin in
theorem memLp (f : C(Icc (0 : ℝ) T, H)) : MemLp (U.indicator (clamped hT f)) 2 volume := by
  letI : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hfin
  apply (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr
  apply MemLp.of_bound (continuous_clamped hT f).stronglyMeasurable.aestronglyMeasurable ‖f‖
  exact Eventually.of_forall (fun t => f.norm_coe_le_norm _)

def toLp (f : C(Icc (0 : ℝ) T, H)) : Lp H 2 (volume : Measure ℝ) :=
  (memLp hT U hU hfin f).toLp (U.indicator (clamped hT f))

theorem toLp_ae (f : C(Icc (0 : ℝ) T, H)) :
    toLp hT U hU hfin f =ᵐ[volume] U.indicator (clamped hT f) := MemLp.coeFn_toLp _

theorem norm_toLp_le (f : C(Icc (0 : ℝ) T, H)) :
    ‖toLp hT U hU hfin f‖ ≤ ‖f‖*‖indicatorConstLp 2 hU hfin (1 : ℝ)‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [toLp_ae hT U hU hfin f,
    (indicatorConstLp_coeFn (p := 2) (hs := hU) (hμs := hfin) (c := (1 : ℝ)))] with t ht hc
  rw [ht, hc]
  by_cases htU : t ∈ U
  · simpa only [indicator_of_mem htU, clamped, Real.norm_eq_abs, abs_one, mul_one] using f.norm_coe_le_norm (projIcc 0 T hT t)
  · simp only [indicator_of_notMem htU, norm_zero, mul_zero, le_refl]

variable [NormedSpace ℝ H]

def linear : C(Icc (0 : ℝ) T, H) →ₗ[ℝ] Lp H 2 (volume : Measure ℝ) where
  toFun := toLp hT U hU hfin
  map_add' f g := by
    apply Lp.ext
    filter_upwards [toLp_ae hT U hU hfin (f+g), toLp_ae hT U hU hfin f,
      toLp_ae hT U hU hfin g, Lp.coeFn_add (toLp hT U hU hfin f) (toLp hT U hU hfin g)] with t ha hf hg hs
    rw [ha, hs]
    change U.indicator (clamped hT (f+g)) t = toLp hT U hU hfin f t+toLp hT U hU hfin g t
    rw [hf, hg]
    by_cases ht : t ∈ U <;> simp [ht, clamped]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [toLp_ae hT U hU hfin (a • f), toLp_ae hT U hU hfin f,
      Lp.coeFn_smul a (toLp hT U hU hfin f)] with t ha hf hs
    change toLp hT U hU hfin (a • f) t = (a • toLp hT U hU hfin f) t
    rw [ha, hs]
    change U.indicator (clamped hT (a • f)) t = a • toLp hT U hU hfin f t
    rw [hf]
    by_cases ht : t ∈ U <;> simp [ht, clamped]

def map : C(Icc (0 : ℝ) T, H) →L[ℝ] Lp H 2 (volume : Measure ℝ) :=
  (linear hT U hU hfin).mkContinuous ‖indicatorConstLp 2 hU hfin (1 : ℝ)‖
    (fun f => by change ‖toLp hT U hU hfin f‖ ≤ _; simpa only [mul_comm] using norm_toLp_le hT U hU hfin f)

theorem map_ae (f : C(Icc (0 : ℝ) T, H)) :
    map hT U hU hfin f =ᵐ[volume] U.indicator (clamped hT f) := toLp_ae hT U hU hfin f

end
end YangMillsUniqueness.ContinuousTimeLpTest
