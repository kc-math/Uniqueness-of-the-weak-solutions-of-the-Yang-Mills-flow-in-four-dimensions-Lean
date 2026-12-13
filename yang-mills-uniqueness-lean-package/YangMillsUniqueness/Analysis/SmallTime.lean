import YangMillsUniqueness.Analysis.IntegralUniqueness
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Choosing the uniqueness interval

Shrinking the interval is proved from Lebesgue integrability. There is no
boundedness assumption on the time coefficient near zero.
-/

open Set MeasureTheory

namespace YangMillsUniqueness

/-- Every integrable coefficient has arbitrarily small prefix integral mass. -/
theorem exists_small_integral_mass {h : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hint : IntegrableOn h (Icc 0 T)) (C : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧ C * (∫ t in Icc 0 τ, h t) < 1 := by
  have hcont : ContinuousWithinAt (fun τ => C * (∫ t in Icc 0 τ, h t))
      (Icc 0 T) 0 :=
    continuousWithinAt_const.mul
      ((intervalIntegral.continuousOn_primitive_Icc hint) 0 ⟨le_rfl, hT.le⟩)
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp hcont 1 (by norm_num)
  let τ := min (T / 2) (δ / 2)
  have hτpos : 0 < τ := lt_min (by linarith) (by linarith)
  have hτT : τ ≤ T := (min_le_left _ _).trans (by linarith)
  have hτδ : τ < δ := (min_le_right _ _).trans_lt (by linarith)
  have hd : dist τ 0 < δ := by simpa [Real.dist_eq, abs_of_pos hτpos] using hτδ
  have hnearτ := hnear ⟨hτpos.le, hτT⟩ hd
  refine ⟨τ, hτpos, hτT, ?_⟩
  have habs : |C * (∫ t in Icc 0 τ, h t)| < 1 := by
    simpa [Real.dist_eq] using hnearτ
  exact (le_abs_self _).trans_lt habs

/-- Local homogeneous integral uniqueness with the exact `L1` time hypothesis.

This proves the real-analysis conclusion of (4.61), not the geometric PDE
estimates that produce its premise.
-/
theorem exists_local_zero_of_prefix_integral_bound {E h : ℝ → ℝ} {T C : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C)
    (hEcont : ContinuousOn E (Icc 0 T))
    (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hh : ∀ t ∈ Icc 0 T, 0 ≤ h t)
    (hint : IntegrableOn h (Icc 0 T))
    (hbound : ∀ t ∈ Icc 0 T, E t ≤ C * (∫ u in Icc 0 t, h u * E u)) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧ ∀ t ∈ Icc 0 τ, E t = 0 := by
  obtain ⟨τ, hτpos, hτT, hmass⟩ := exists_small_integral_mass hT hint C
  have hsub : Icc (0 : ℝ) τ ⊆ Icc 0 T := Icc_subset_Icc_right hτT
  have hprod := hint.mul_continuousOn hEcont isCompact_Icc
  refine ⟨τ, hτpos, hτT, ?_⟩
  apply eq_zero_of_prefix_integral_contraction (hEcont.mono hsub)
    (fun t ht => hE t (hsub ht)) (fun t ht => hh t (hsub ht))
    (hint.mono_set hsub) (hprod.mono_set hsub) hC hmass
  exact fun t ht => hbound t (hsub ht)

end YangMillsUniqueness
