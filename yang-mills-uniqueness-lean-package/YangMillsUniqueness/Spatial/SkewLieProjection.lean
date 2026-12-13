import YangMillsUniqueness.Geometry.MatrixFiber
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Orthogonal projection onto a skew matrix Lie algebra

For the actual Frobenius metric, the commutator by a skew matrix is
skew-adjoint. If it preserves a real matrix subspace, it also preserves
the orthogonal complement, so it commutes with the actual orthogonal
projection. A commutator-closed subspace of skew matrices supplies this
invariance for every one of its elements.

All subspaces here are finite dimensional. Closedness and existence of
their orthogonal projections follow from the actual matrix fibre; they
are not additional analytic assumptions.
-/

namespace YangMillsUniqueness.Spatial.SkewLieProjection
noncomputable section
open Geometry
set_option maxSynthPendingDepth 2

variable {rank : ℕ}

/-- The adjoint of a real matrix commutator is the commutator by the
transpose, for the genuine Frobenius inner product. -/
theorem inner_commutator (a x y : MatrixFiber rank) :
    inner ℝ ⁅a, x⁆ y = inner ℝ x ⁅MatrixFiber.transpose a, y⁆ := by
  simp only [Ring.lie_def, inner_sub_left, inner_sub_right]
  rw [MatrixFiber.inner_mul_left a x y, MatrixFiber.inner_mul_right x a y]

/-- In particular, the commutator by a skew matrix is skew-adjoint. -/
theorem inner_commutator_skew (a x y : MatrixFiber rank)
    (ha : MatrixFiber.transpose a = -a) :
    inner ℝ ⁅a, x⁆ y = -inner ℝ x ⁅a, y⁆ := by
  have hneg : ⁅-a, y⁆ = -⁅a, y⁆ := by
    simp only [Ring.lie_def, neg_mul, mul_neg]
    abel
  rw [inner_commutator, ha, hneg, inner_neg_right]

/-- Every real matrix subspace is closed, without a supplied completeness premise. -/
theorem subspace_isClosed (L : Submodule ℝ (MatrixFiber rank)) : IsClosed (L : Set (MatrixFiber rank)) :=
  L.closed_of_finiteDimensional

/-- A fixed skew commutator preserving L commutes with its actual
Frobenius orthogonal projection. -/
theorem starProjection_commutator_of_invariant
    (L : Submodule ℝ (MatrixFiber rank)) (a : MatrixFiber rank)
    (hskew : MatrixFiber.transpose a = -a)
    (hinvariant : ∀ y ∈ L, ⁅a, y⁆ ∈ L) (x : MatrixFiber rank) :
    L.starProjection ⁅a, x⁆ = ⁅a, L.starProjection x⁆ := by
  apply L.eq_starProjection_of_mem_of_inner_eq_zero
    (hinvariant _ (L.starProjection_apply_mem x))
  intro y hy
  have hsub : ⁅a, x-L.starProjection x⁆ = ⁅a, x⁆-⁅a, L.starProjection x⁆ := by
    simp only [Ring.lie_def, mul_sub, sub_mul]
    abel
  rw [← hsub, inner_commutator_skew a _ y hskew,
    L.starProjection_inner_eq_zero x _ (hinvariant y hy), neg_zero]

/-- Closure under the actual matrix commutator and skewness of the
subspace give projection commutation for each Lie algebra element. -/
theorem starProjection_commutator
    (L : Submodule ℝ (MatrixFiber rank))
    (hbracket : ∀ a ∈ L, ∀ b ∈ L, ⁅a, b⁆ ∈ L)
    (hskew : ∀ a ∈ L, MatrixFiber.transpose a = -a)
    {a : MatrixFiber rank} (ha : a ∈ L) (x : MatrixFiber rank) :
    L.starProjection ⁅a, x⁆ = ⁅a, L.starProjection x⁆ :=
  starProjection_commutator_of_invariant L a (hskew a ha) (hbracket a ha) x

/-- The same commutation as equality of actual continuous linear maps. -/
theorem starProjection_comp_commutator
    (L : Submodule ℝ (MatrixFiber rank))
    (hbracket : ∀ a ∈ L, ∀ b ∈ L, ⁅a, b⁆ ∈ L)
    (hskew : ∀ a ∈ L, MatrixFiber.transpose a = -a)
    {a : MatrixFiber rank} (ha : a ∈ L) :
    L.starProjection.comp (Reuse.realCommutator a) =
      (Reuse.realCommutator a).comp L.starProjection := by
  apply ContinuousLinearMap.ext
  intro x
  exact starProjection_commutator L hbracket hskew ha x

/-- The projected field is automatically skew when the target algebra is skew. -/
theorem transpose_starProjection
    (L : Submodule ℝ (MatrixFiber rank))
    (hskew : ∀ a ∈ L, MatrixFiber.transpose a = -a) (x : MatrixFiber rank) :
    MatrixFiber.transpose (L.starProjection x) = -(L.starProjection x) :=
  hskew _ (L.starProjection_apply_mem x)

end
end YangMillsUniqueness.Spatial.SkewLieProjection
