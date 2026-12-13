import YangMillsUniqueness.Model.WeakSolution
import YangMillsUniqueness.Spatial.WeakSobolevClosed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Nonzero compact smooth tests

These theorems explicitly witness the intended test families. In this
version of Mathlib the order `∞` is smooth, whereas the top element of
`WithTop ℕ∞` denotes analytic regularity. Compactly supported analytic
functions would not give the intended distributional derivative.

Every interior point of an open spatial domain or positive time interval
admits an actual test which is one at that point and takes values in [0,1].
-/

namespace YangMillsUniqueness.Model

open Set Spatial.WeakCoulombAlignment Spatial.WeakSobolevClosed
open scoped ContDiff Topology

/-- The actual spatial weak-derivative tests are nontrivial at every
interior point; they are not compactly supported analytic functions. -/
theorem exists_spatialTest_eq_one {U : Set Domain} (hU : IsOpen U)
    {x : Domain} (hx : x ∈ U) :
    ∃ τ : TestFunction U, τ.fn x = 1 ∧ Set.range τ.fn ⊆ Icc 0 1 := by
  obtain ⟨f, hs, hc, hd, hr, hx⟩ := exists_contDiff_tsupport_subset (hU.mem_nhds hx)
  exact ⟨⟨f, hd, hc, hs⟩, hx, hr⟩

/-- The temporal weak-derivative interface admits a nonzero smooth test at
any time strictly between its endpoints. -/
theorem exists_timeTest_eq_one {T t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∃ η : ℝ → ℝ, IsTimeTest T η ∧ η t = 1 ∧ Set.range η ⊆ Icc 0 1 := by
  obtain ⟨f, hs, hc, hd, hr, hx⟩ := exists_contDiff_tsupport_subset (isOpen_Ioo.mem_nhds ht)
  exact ⟨f, ⟨hd, hc, hs⟩, hx, hr⟩

end YangMillsUniqueness.Model
