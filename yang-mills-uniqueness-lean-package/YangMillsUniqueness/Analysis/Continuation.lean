import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Forward continuation of equality

The restart premise is explicit. For the Yang--Mills application it must be
derived from positive-time smooth gauges and classical uniqueness.
-/

open Set

namespace YangMillsUniqueness

/-- Closedness of the coincidence set and local forward uniqueness propagate
equality through a whole closed interval. No backward uniqueness is assumed. -/
theorem eqOn_of_closed_coincidence_and_forward_restart
    {V : Type*} {f g : ℝ → V} {a b : ℝ}
    (hclosed : IsClosed ({t | f t = g t} ∩ Icc a b))
    (hinit : f a = g a)
    (hrestart : ∀ t ∈ Ico a b, f t = g t →
      ∃ u : ℝ, t < u ∧ u ≤ b ∧ EqOn f g (Icc t u)) :
    EqOn f g (Icc a b) := by
  have hsub : Icc a b ⊆ {t | f t = g t} := by
    apply hclosed.Icc_subset_of_forall_exists_gt hinit
    intro t ht y hy
    obtain ⟨u, htu, _, heq⟩ := hrestart t ht.2 ht.1
    let z := min u y
    have htz : t < z := lt_min htu hy
    have hzu : z ≤ u := min_le_left _ _
    have hzy : z ≤ y := min_le_right _ _
    exact ⟨z, heq ⟨htz.le, hzu⟩, htz, hzy⟩
  exact fun t ht => hsub ht

/-- A convenient continuous-curve instance of the forward continuation theorem.
The more general theorem above only needs relative closedness on the interval. -/
theorem eqOn_of_continuous_and_forward_restart
    {V : Type*} [TopologicalSpace V] [T2Space V] {f g : ℝ → V} {a b : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hinit : f a = g a)
    (hrestart : ∀ t ∈ Ico a b, f t = g t →
      ∃ u : ℝ, t < u ∧ u ≤ b ∧ EqOn f g (Icc t u)) :
    EqOn f g (Icc a b) :=
  eqOn_of_closed_coincidence_and_forward_restart
    ((isClosed_eq hf hg).inter isClosed_Icc) hinit hrestart

end YangMillsUniqueness
