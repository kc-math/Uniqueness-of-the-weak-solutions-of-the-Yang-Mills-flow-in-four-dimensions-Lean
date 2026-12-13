import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.Compact

/-!
# A bounded lower semicontinuous energy attains its minimum

The closed epigraph inside a compact strip reduces the direct-method
minimum to the ordinary extreme value theorem for its height coordinate.
-/

namespace YangMillsUniqueness.CompactLowerSemicontinuous

open Set

/-- A bounded nonnegative lower semicontinuous real energy on a nonempty
compact space has an actual minimizer. No continuous energy is assumed. -/
theorem exists_minimizer {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (E : X → ℝ) (hE : LowerSemicontinuous E) {R : ℝ}
    (hlo : ∀ x, 0 ≤ E x) (hhi : ∀ x, E x ≤ R) :
    ∃ x₀, ∀ x, E x₀ ≤ E x := by
  let T : Set (X × ℝ) := (univ ×ˢ Icc 0 R) ∩ {p | E p.1 ≤ p.2}
  have hc : IsCompact T :=
    (isCompact_univ.prod isCompact_Icc).inter_right hE.isClosed_epigraph
  obtain ⟨x⟩ := ‹Nonempty X›
  have hn : T.Nonempty :=
    ⟨(x, E x), ⟨⟨mem_univ x, hlo x, hhi x⟩, (show E x ≤ E x from le_rfl)⟩⟩
  obtain ⟨p, hp, hm⟩ := hc.exists_isMinOn hn continuous_snd.continuousOn
  refine ⟨p.1, ?_⟩
  intro y
  have hy : (y, E y) ∈ T :=
    ⟨⟨mem_univ y, hlo y, hhi y⟩, (show E y ≤ E y from le_rfl)⟩
  exact hp.2.trans (hm hy)

end YangMillsUniqueness.CompactLowerSemicontinuous
