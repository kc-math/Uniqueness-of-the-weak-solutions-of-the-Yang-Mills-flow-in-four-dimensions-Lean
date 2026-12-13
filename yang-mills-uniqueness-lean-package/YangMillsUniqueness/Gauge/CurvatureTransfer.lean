import YangMillsUniqueness.Gauge.ForcedMatrixEstimate
import YangMillsUniqueness.Geometry.CoordinateCurvature
import Mathlib.Tactic.NoncommRing

/-!
# Actual Frobenius curvature transfer on an overlap

The two curvature fields transform by two different orthogonal matrices.
Their discrepancy is bounded by the original discrepancy plus the error in
those matrices. This is the pointwise algebra/norm estimate behind (4.54),
derived from the actual conjugation formula rather than assumed.
-/

open YangMillsUniqueness.Geometry

namespace YangMillsUniqueness.Gauge

variable {rank : ℕ}

/-- Difference of two conjugated curvatures, with the transition error made
explicit. Matrix inverse is transpose for the orthogonal gauges. -/
theorem curvature_transfer_decomposition (F₁ F₂ Q₁ Q₂ : MatrixFiber rank) :
    MatrixFiber.transpose Q₂ * F₂ * Q₂ - MatrixFiber.transpose Q₁ * F₁ * Q₁ =
      MatrixFiber.transpose Q₁ * (F₂ - F₁) * Q₁ +
      MatrixFiber.transpose (Q₂ - Q₁) * F₂ * Q₂ +
      MatrixFiber.transpose Q₁ * F₂ * (Q₂ - Q₁) := by
  have htrans : MatrixFiber.transpose (Q₂ - Q₁) =
      MatrixFiber.transpose Q₂ - MatrixFiber.transpose Q₁ := rfl
  rw [htrans]
  noncomm_ring

/-- The linear pointwise transfer estimate, with dimension-independent
constants because orthogonal matrix actions are Frobenius isometries. -/
theorem norm_curvature_transfer_le (F₁ F₂ Q₁ Q₂ : MatrixFiber rank)
    (hQ₁ : Q₁ * MatrixFiber.transpose Q₁ = 1)
    (hQ₂ : Q₂ * MatrixFiber.transpose Q₂ = 1) :
    ‖MatrixFiber.transpose Q₂ * F₂ * Q₂ - MatrixFiber.transpose Q₁ * F₁ * Q₁‖ ≤
      ‖F₂ - F₁‖ + 2 * ‖Q₂ - Q₁‖ * ‖F₂‖ := by
  have hleft : MatrixFiber.transpose (MatrixFiber.transpose Q₁) *
      MatrixFiber.transpose Q₁ = 1 := by simpa using hQ₁
  have hmain : ‖MatrixFiber.transpose Q₁ * (F₂ - F₁) * Q₁‖ = ‖F₂ - F₁‖ := by
    rw [norm_right_mul_orthogonal _ Q₁ hQ₁,
      norm_left_mul_orthogonal _ _ hleft]
  have hfirst : ‖MatrixFiber.transpose (Q₂ - Q₁) * F₂ * Q₂‖ ≤
      ‖Q₂ - Q₁‖ * ‖F₂‖ := by
    rw [norm_right_mul_orthogonal _ Q₂ hQ₂]
    simpa only [MatrixFiber.norm_transpose] using
      norm_mul_le (MatrixFiber.transpose (Q₂ - Q₁)) F₂
  have hsecond : ‖MatrixFiber.transpose Q₁ * F₂ * (Q₂ - Q₁)‖ ≤
      ‖Q₂ - Q₁‖ * ‖F₂‖ := by
    rw [mul_assoc, norm_left_mul_orthogonal _ _ hleft]
    simpa only [mul_comm] using norm_mul_le F₂ (Q₂ - Q₁)
  rw [curvature_transfer_decomposition]
  have htriangle := (norm_add_le
    (MatrixFiber.transpose Q₁ * (F₂ - F₁) * Q₁ +
      MatrixFiber.transpose (Q₂ - Q₁) * F₂ * Q₂)
    (MatrixFiber.transpose Q₁ * F₂ * (Q₂ - Q₁))).trans
    (add_le_add_left (norm_add_le _ _) _)
  rw [hmain] at htriangle
  linarith

/-- Squared transfer estimate for curvature energy on an overlap. -/
theorem norm_sq_curvature_transfer_le (F₁ F₂ Q₁ Q₂ : MatrixFiber rank)
    (hQ₁ : Q₁ * MatrixFiber.transpose Q₁ = 1)
    (hQ₂ : Q₂ * MatrixFiber.transpose Q₂ = 1) :
    ‖MatrixFiber.transpose Q₂ * F₂ * Q₂ - MatrixFiber.transpose Q₁ * F₁ * Q₁‖ ^ 2 ≤
      2 * ‖F₂ - F₁‖ ^ 2 + 8 * ‖Q₂ - Q₁‖ ^ 2 * ‖F₂‖ ^ 2 := by
  have h := norm_curvature_transfer_le F₁ F₂ Q₁ Q₂ hQ₁ hQ₂
  have hnonneg := norm_nonneg
    (MatrixFiber.transpose Q₂ * F₂ * Q₂ - MatrixFiber.transpose Q₁ * F₁ * Q₁)
  have hsum : 0 ≤ ‖F₂ - F₁‖ + 2 * ‖Q₂ - Q₁‖ * ‖F₂‖ := by positivity
  have hsq := (sq_le_sq₀ hnonneg hsum).mpr h
  nlinarith [sq_nonneg (‖F₂ - F₁‖ - 2 * ‖Q₂ - Q₁‖ * ‖F₂‖)]

/-- The same estimate for the full Euclidean two-form energy, with the
conventional factor one half and actual Frobenius coefficient norms. -/
theorem twoFormEnergy_curvature_transfer_le
    (F₁ F₂ : Fin 4 → Fin 4 → MatrixFiber rank) (Q₁ Q₂ : MatrixFiber rank)
    (hQ₁ : Q₁ * MatrixFiber.transpose Q₁ = 1)
    (hQ₂ : Q₂ * MatrixFiber.transpose Q₂ = 1) :
    CoordinateCurvature.twoFormNormSq
      (fun i j => MatrixFiber.transpose Q₂ * F₂ i j * Q₂ -
        MatrixFiber.transpose Q₁ * F₁ i j * Q₁) ≤
      2 * CoordinateCurvature.twoFormNormSq (fun i j => F₂ i j - F₁ i j) +
        8 * ‖Q₂ - Q₁‖ ^ 2 * CoordinateCurvature.twoFormNormSq F₂ := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) =>
    Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) =>
      norm_sq_curvature_transfer_le (F₁ i j) (F₂ i j) Q₁ Q₂ hQ₁ hQ₂))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  unfold CoordinateCurvature.twoFormNormSq
  nlinarith

end YangMillsUniqueness.Gauge
