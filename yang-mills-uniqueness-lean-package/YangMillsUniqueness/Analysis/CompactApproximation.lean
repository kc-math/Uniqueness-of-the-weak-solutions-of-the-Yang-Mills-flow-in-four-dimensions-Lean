import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
# Compactness from uniform approximations by totally bounded sets

Finite nets for the approximating sets give finite nets for the original
family. This is the metric step used after obtaining uniform cutoff and
mollification estimates, not an assumed compactness of that original family.
-/

namespace YangMillsUniqueness.CompactApproximation
open Set Metric

variable {E : Type*} [PseudoMetricSpace E]

theorem totallyBounded_of_uniform_approximations {s : Set E}
    (happrox : ∀ ε > 0, ∃ t : Set E, TotallyBounded t ∧
      ∀ x ∈ s, ∃ y ∈ t, dist x y < ε) : TotallyBounded s := by
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨t, ht, hnear⟩ := happrox (ε / 2) (half_pos hε)
  obtain ⟨c, hc, hcover⟩ := Metric.totallyBounded_iff.mp ht (ε / 2) (half_pos hε)
  refine ⟨c, hc, ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hnear x hx
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcover hy)
  refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩
  have hd := mem_ball.mp hyz
  apply mem_ball.mpr
  linarith [dist_triangle x y z]

theorem isCompact_closure_of_uniform_approximations [CompleteSpace E] {s : Set E}
    (happrox : ∀ ε > 0, ∃ t : Set E, TotallyBounded t ∧
      ∀ x ∈ s, ∃ y ∈ t, dist x y < ε) : IsCompact (closure s) :=
  (totallyBounded_of_uniform_approximations happrox).closure.isCompact_of_isClosed
    isClosed_closure

end YangMillsUniqueness.CompactApproximation
