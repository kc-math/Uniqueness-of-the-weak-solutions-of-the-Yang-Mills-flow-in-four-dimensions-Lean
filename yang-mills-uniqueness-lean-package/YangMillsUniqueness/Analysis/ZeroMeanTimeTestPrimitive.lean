import YangMillsUniqueness.Model.SmoothTestFunctions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# An actual compact smooth primitive of a zero-mean time test

Every genuine compact smooth test supported strictly inside the time
interval, with zero integral, is the derivative of another such test.
The primitive is an actual interval integral; its support is controlled
by compact extrema, not an assumed test-function antiderivative.
-/

namespace YangMillsUniqueness.ZeroMeanTimeTestPrimitive
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

theorem exists_primitive {T : ℝ} (ψ : ℝ → ℝ) (hψ : Model.IsTimeTest T ψ)
    (hmean : (∫ t, ψ t)=0) :
    ∃ η : ℝ → ℝ, Model.IsTimeTest T η ∧ ∀ t, deriv η t=ψ t := by
  by_cases hz : ψ=0
  · subst ψ
    refine ⟨0,?_,?_⟩
    · exact ⟨contDiff_const,by simp [HasCompactSupport,tsupport,Function.support],
        by simp [tsupport,Function.support]⟩
    · intro t
      simp
  have hK : (tsupport ψ).Nonempty := by
    by_contra h
    exact hz (tsupport_eq_empty_iff.mp (not_nonempty_iff_eq_empty.mp h))
  obtain ⟨l,hl,hmin⟩ := hψ.2.1.isCompact.exists_isMinOn hK (continuousOn_id : ContinuousOn (fun t : ℝ => t) (tsupport ψ))
  obtain ⟨u,hu,hmax⟩ := hψ.2.1.isCompact.exists_isMaxOn hK (continuousOn_id : ContinuousOn (fun t : ℝ => t) (tsupport ψ))
  have hl0 : 0<l := (hψ.2.2 hl).1
  have huT : u<T := (hψ.2.2 hu).2
  let a := l/2
  let b := (u+T)/2
  have ha0 : 0<a := by dsimp [a]; linarith
  have hbT : b<T := by dsimp [b]; linarith
  have hsub : tsupport ψ ⊆ Ioo a b := by
    intro t ht
    have hlt : l≤t := hmin ht
    have htu : t≤u := hmax ht
    dsimp [a,b]
    constructor <;> linarith
  let η : ℝ → ℝ := fun t => ∫ s in a..t, ψ s
  have hder (t : ℝ) : HasDerivAt η (ψ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hψ.1.continuous.intervalIntegrable a t)
      hψ.1.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hψ.1.continuous.continuousAt
  have hdiff : ContDiff ℝ (⊤ : ℕ∞) η := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun t => (hder t).differentiableAt,?_⟩
    have he : deriv η=ψ := funext fun t => (hder t).deriv
    rw [he]
    exact hψ.1
  have hleft (x : ℝ) (hx : x≤a) : η x=0 := by
    change (∫ s in a..x, ψ s)=0
    calc
      _ = ∫ s in a..x, (0 : ℝ) := intervalIntegral.integral_congr (by
        intro s hs
        rw [uIcc_of_ge hx] at hs
        exact image_eq_zero_of_notMem_tsupport (fun h => (not_lt_of_ge hs.2) (hsub h).1))
      _ = 0 := by simp
  have hright (x : ℝ) (hx : b≤x) : η x=0 := by
    change (∫ s in a..x, ψ s)=0
    rw [intervalIntegral.integral_eq_integral_of_support_subset (fun s hs =>
      ⟨(hsub (subset_tsupport ψ hs)).1,((hsub (subset_tsupport ψ hs)).2).le.trans hx⟩),hmean]
  have hs : Function.support η ⊆ Icc a b := by
    intro x hx
    constructor
    · by_contra h
      exact hx (hleft x (le_of_not_ge h))
    · by_contra h
      exact hx (hright x (le_of_not_ge h))
  have hcompact : HasCompactSupport η := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  have hsupport : tsupport η ⊆ Ioo 0 T :=
    (closure_minimal hs isClosed_Icc).trans (fun _ hx => ⟨ha0.trans_le hx.1,hx.2.trans_lt hbT⟩)
  exact ⟨η,⟨hdiff,hcompact,hsupport⟩,fun t => (hder t).deriv⟩

end
end YangMillsUniqueness.ZeroMeanTimeTestPrimitive
