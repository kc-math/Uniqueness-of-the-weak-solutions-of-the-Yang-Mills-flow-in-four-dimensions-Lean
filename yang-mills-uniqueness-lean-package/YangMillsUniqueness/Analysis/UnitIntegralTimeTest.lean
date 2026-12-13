import YangMillsUniqueness.Model.SmoothTestFunctions
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# A genuine compact smooth time test with integral one

A normalized bump centered at T/2, with outer radius T/4, is supported
strictly inside the time interval. Its normalization is the actual
Lebesgue integral, whose strict positivity is proved for smooth bumps.
-/

namespace YangMillsUniqueness.UnitIntegralTimeTest
noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

def bump {T : ℝ} (hT : 0<T) : ContDiffBump (T/2) where
  rIn := T/8
  rOut := T/4
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

def test {T : ℝ} (hT : 0<T) : ℝ → ℝ := (bump hT).normed volume

theorem isTimeTest {T : ℝ} (hT : 0<T) : Model.IsTimeTest T (test hT) := by
  refine ⟨(bump hT).contDiff_normed,(bump hT).hasCompactSupport_normed,?_⟩
  change tsupport ((bump hT).normed volume) ⊆ Ioo 0 T
  rw [(bump hT).tsupport_normed_eq]
  intro t ht
  change |t-T/2|≤T/4 at ht
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  constructor <;> linarith

theorem integral_test {T : ℝ} (hT : 0<T) : (∫ t, test hT t)=1 :=
  (bump hT).integral_normed

theorem exists_unit_integral {T : ℝ} (hT : 0<T) :
    ∃ χ : ℝ → ℝ, Model.IsTimeTest T χ ∧ (∫ t,χ t)=1 :=
  ⟨test hT,isTimeTest hT,integral_test hT⟩

theorem integral_Icc_eq {T : ℝ} {χ : ℝ → ℝ} (hχ : Model.IsTimeTest T χ) :
    (∫ t in Icc 0 T,χ t)=∫ t,χ t := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  apply image_eq_zero_of_notMem_tsupport
  intro hs
  exact ht ⟨(hχ.2.2 hs).1.le,(hχ.2.2 hs).2.le⟩

theorem exists_unit_integral_Icc {T : ℝ} (hT : 0<T) :
    ∃ χ : ℝ → ℝ, Model.IsTimeTest T χ ∧ (∫ t in Icc 0 T,χ t)=1 :=
  ⟨test hT,isTimeTest hT,(integral_Icc_eq (isTimeTest hT)).trans (integral_test hT)⟩

end
end YangMillsUniqueness.UnitIntegralTimeTest
