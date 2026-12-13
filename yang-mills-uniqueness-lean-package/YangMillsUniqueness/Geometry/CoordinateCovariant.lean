import YangMillsUniqueness.Geometry.CoordinateGauge
import YangMillsUniqueness.Gauge.CurvatureTransfer

/-!
# Actual coordinate covariant derivatives and overlap transfer

The derivative here is the Frechet derivative plus the actual matrix
commutator. Gauge covariance and the difference-of-connections correction
are derived. This is the flat-coordinate tensor-coefficient calculation
behind (4.55); it does not establish curved-chart estimates or a weak
integration-by-parts theorem.
-/

namespace YangMillsUniqueness.Geometry

noncomputable section

open CoordinateGauge Reuse Reuse.LpCommutator
open scoped ContDiff

namespace CoordinateCovariant

variable {rank : ℕ}

/-- Covariant derivative of an adjoint-valued coefficient in a constant
coordinate direction, for a genuine matrix connection on R4. -/
def derivative (A : MatrixConnection rank) (φ : EuclideanFour → MatrixFiber rank)
    (x : EuclideanFour) (i : Fin 4) : MatrixFiber rank :=
  fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 4) ℝ i) + ⁅A x i, φ x⁆

/-- Actual smooth curvature coefficients are smooth; they can therefore
be inserted into the covariant-derivative theorems below. -/
theorem contDiff_curvature (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ ∞ (fun x => A x i)) (i j : Fin 4) :
    ContDiff ℝ ∞ (fun x => CoordinateCurvature.curvature A x i j) := by
  have hd (i j : Fin 4) : ContDiff ℝ ∞
      (fun x => CoordinateCurvature.derivativeArray A x i j) :=
    ((hA j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact ((hd i j).sub (hd j i)).add
    ((Calculus.contDiff_mul (hA i) (hA j)).sub (Calculus.contDiff_mul (hA j) (hA i)))

/-- Covariance of the actual differentiated conjugated field. -/
theorem derivative_gaugeTransform (A : MatrixConnection rank)
    (u v φ : EuclideanFour → MatrixFiber rank)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hφ : ContDiff ℝ ∞ φ)
    (huv : ∀ x, u x * v x = 1) (hvu : ∀ x, v x * u x = 1)
    (x : EuclideanFour) (i : Fin 4) :
    derivative (gaugeTransform A u v) (gaugeConjugate u v φ) x i =
      v x * derivative A φ x i * u x := by
  unfold derivative gaugeConjugate gaugeTransform
  rw [Calculus.directional_mul
    ((Calculus.contDiff_mul hv hφ).differentiable (by simp) x)
    (hu.differentiable (by simp) x),
    Calculus.directional_mul (hv.differentiable (by simp) x)
      (hφ.differentiable (by simp) x),
    Calculus.directional_inverse hu hv huv hvu]
  rw [add_mul]
  exact Algebra.covariant_derivative (u x) (v x) (A x i)
    (fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) (φ x)
    (fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 4) ℝ i)) (huv x)

/-- Orthogonal specialization uses the constructed transpose inverse. -/
theorem derivative_orthogonalGaugeTransform (A : MatrixConnection rank)
    (Q φ : EuclideanFour → MatrixFiber rank)
    (hQ : ContDiff ℝ ∞ Q) (hφ : ContDiff ℝ ∞ φ)
    (horth : ∀ x, Q x * MatrixFiber.transpose (Q x) = 1)
    (x : EuclideanFour) (i : Fin 4) :
    derivative (orthogonalGaugeTransform A Q)
      (fun y => MatrixFiber.transpose (Q y) * φ y * Q y) x i =
      MatrixFiber.transpose (Q x) * derivative A φ x i * Q x :=
  derivative_gaugeTransform A Q _ φ hQ (MatrixFiber.transposeL.contDiff.comp hQ)
    hφ horth (fun y => orthogonal_inverse (Q y) (horth y)) x i

/-- Converting the difference of derivatives with their own connections to
a derivative with the first connection creates the `[b,F₂]` term. -/
theorem derivative_difference (A₁ A₂ : MatrixConnection rank)
    (φ₁ φ₂ : EuclideanFour → MatrixFiber rank) (x : EuclideanFour) (i : Fin 4)
    (hφ₁ : DifferentiableAt ℝ φ₁ x) (hφ₂ : DifferentiableAt ℝ φ₂ x) :
    derivative A₂ φ₂ x i - derivative A₁ φ₁ x i =
      derivative A₁ (fun y => φ₂ y - φ₁ y) x i + ⁅A₂ x i - A₁ x i, φ₂ x⁆ := by
  unfold derivative
  rw [fderiv_fun_sub hφ₂ hφ₁]
  simp only [sub_apply, Ring.lie_def]
  noncomm_ring

/-- The norm cost of that connection correction is genuinely bounded by
the product of the two Frobenius norms. -/
theorem norm_derivative_difference_le (A₁ A₂ : MatrixConnection rank)
    (φ₁ φ₂ : EuclideanFour → MatrixFiber rank) (x : EuclideanFour) (i : Fin 4)
    (hφ₁ : DifferentiableAt ℝ φ₁ x) (hφ₂ : DifferentiableAt ℝ φ₂ x) :
    ‖derivative A₂ φ₂ x i - derivative A₁ φ₁ x i‖ ≤
      ‖derivative A₁ (fun y => φ₂ y - φ₁ y) x i‖ +
        2 * ‖A₂ x i - A₁ x i‖ * ‖φ₂ x‖ := by
  rw [derivative_difference A₁ A₂ φ₁ φ₂ x i hφ₁ hφ₂]
  exact (norm_add_le _ _).trans (add_le_add_right (norm_commutator_le _ _) _)

/-- The reverse conversion retains the same commutator cost. -/
theorem norm_first_derivative_difference_le (A₁ A₂ : MatrixConnection rank)
    (φ₁ φ₂ : EuclideanFour → MatrixFiber rank) (x : EuclideanFour) (i : Fin 4)
    (hφ₁ : DifferentiableAt ℝ φ₁ x) (hφ₂ : DifferentiableAt ℝ φ₂ x) :
    ‖derivative A₁ (fun y => φ₂ y - φ₁ y) x i‖ ≤
      ‖derivative A₂ φ₂ x i - derivative A₁ φ₁ x i‖ +
        2 * ‖A₂ x i - A₁ x i‖ * ‖φ₂ x‖ := by
  have he := derivative_difference A₁ A₂ φ₁ φ₂ x i hφ₁ hφ₂
  have hr : derivative A₁ (fun y => φ₂ y - φ₁ y) x i =
      (derivative A₂ φ₂ x i - derivative A₁ φ₁ x i) -
        ⁅A₂ x i - A₁ x i, φ₂ x⁆ := by rw [he]; abel
  rw [hr]
  exact (norm_sub_le _ _).trans (add_le_add_right (norm_commutator_le _ _) _)

/-- Pointwise derivative transfer after two different orthogonal gauge
changes. Its last two product terms are the sources of the curvature and
weighted-overlap terms in (4.55). -/
theorem norm_own_derivative_transfer_le (A₁ A₂ : MatrixConnection rank)
    (φ₁ φ₂ Q₁ Q₂ : EuclideanFour → MatrixFiber rank)
    (hφ₁ : ContDiff ℝ ∞ φ₁) (hφ₂ : ContDiff ℝ ∞ φ₂)
    (hQ₁ : ContDiff ℝ ∞ Q₁) (hQ₂ : ContDiff ℝ ∞ Q₂)
    (ho₁ : ∀ x, Q₁ x * MatrixFiber.transpose (Q₁ x) = 1)
    (ho₂ : ∀ x, Q₂ x * MatrixFiber.transpose (Q₂ x) = 1)
    (x : EuclideanFour) (i : Fin 4) :
    ‖derivative (orthogonalGaugeTransform A₂ Q₂)
        (fun y => MatrixFiber.transpose (Q₂ y) * φ₂ y * Q₂ y) x i -
      derivative (orthogonalGaugeTransform A₁ Q₁)
        (fun y => MatrixFiber.transpose (Q₁ y) * φ₁ y * Q₁ y) x i‖ ≤
      ‖derivative A₁ (fun y => φ₂ y - φ₁ y) x i‖ +
        2 * ‖A₂ x i - A₁ x i‖ * ‖φ₂ x‖ +
        2 * ‖Q₂ x - Q₁ x‖ * ‖derivative A₂ φ₂ x i‖ := by
  rw [derivative_orthogonalGaugeTransform A₂ Q₂ φ₂ hQ₂ hφ₂ ho₂,
    derivative_orthogonalGaugeTransform A₁ Q₁ φ₁ hQ₁ hφ₁ ho₁]
  exact (Gauge.norm_curvature_transfer_le _ _ _ _ (ho₁ x) (ho₂ x)).trans
    (add_le_add_left (norm_derivative_difference_le A₁ A₂ φ₁ φ₂ x i
      (hφ₁.differentiable (by simp) x) (hφ₂.differentiable (by simp) x)) _)

/-- Transfer for the discrepancy differentiated with the first connection
on both charts. Both connection-difference terms are kept. Applying this
to the smooth curvature coefficients and then Holder produces the
`K * E` terms; the transition error produces the `Λ * H` term. -/
theorem norm_first_derivative_transfer_le (A₁ A₂ : MatrixConnection rank)
    (φ₁ φ₂ Q₁ Q₂ : EuclideanFour → MatrixFiber rank)
    (hφ₁ : ContDiff ℝ ∞ φ₁) (hφ₂ : ContDiff ℝ ∞ φ₂)
    (hQ₁ : ContDiff ℝ ∞ Q₁) (hQ₂ : ContDiff ℝ ∞ Q₂)
    (ho₁ : ∀ x, Q₁ x * MatrixFiber.transpose (Q₁ x) = 1)
    (ho₂ : ∀ x, Q₂ x * MatrixFiber.transpose (Q₂ x) = 1)
    (x : EuclideanFour) (i : Fin 4) :
    ‖derivative (orthogonalGaugeTransform A₁ Q₁)
      (fun y => MatrixFiber.transpose (Q₂ y) * φ₂ y * Q₂ y -
        MatrixFiber.transpose (Q₁ y) * φ₁ y * Q₁ y) x i‖ ≤
      ‖derivative A₁ (fun y => φ₂ y - φ₁ y) x i‖ +
        2 * ‖A₂ x i - A₁ x i‖ * ‖φ₂ x‖ +
        2 * ‖Q₂ x - Q₁ x‖ * ‖derivative A₂ φ₂ x i‖ +
        2 * ‖orthogonalGaugeTransform A₂ Q₂ x i -
          orthogonalGaugeTransform A₁ Q₁ x i‖ * ‖φ₂ x‖ := by
  have hψ₁ := Calculus.contDiff_mul
    (Calculus.contDiff_mul (MatrixFiber.transposeL.contDiff.comp hQ₁) hφ₁) hQ₁
  have hψ₂ := Calculus.contDiff_mul
    (Calculus.contDiff_mul (MatrixFiber.transposeL.contDiff.comp hQ₂) hφ₂) hQ₂
  have hb := norm_first_derivative_difference_le
    (orthogonalGaugeTransform A₁ Q₁) (orthogonalGaugeTransform A₂ Q₂)
    (fun y => MatrixFiber.transpose (Q₁ y) * φ₁ y * Q₁ y)
    (fun y => MatrixFiber.transpose (Q₂ y) * φ₂ y * Q₂ y) x i
    (hψ₁.differentiable (by simp) x) (hψ₂.differentiable (by simp) x)
  have hn : ‖MatrixFiber.transpose (Q₂ x) * φ₂ x * Q₂ x‖ = ‖φ₂ x‖ := by
    rw [Gauge.norm_right_mul_orthogonal _ _ (ho₂ x),
      Gauge.norm_left_mul_orthogonal _ _ (by simpa using ho₂ x)]
  rw [hn] at hb
  exact hb.trans (add_le_add_left
    (norm_own_derivative_transfer_le A₁ A₂ φ₁ φ₂ Q₁ Q₂ hφ₁ hφ₂ hQ₁ hQ₂ ho₁ ho₂ x i) _)

end CoordinateCovariant
end
end YangMillsUniqueness.Geometry
