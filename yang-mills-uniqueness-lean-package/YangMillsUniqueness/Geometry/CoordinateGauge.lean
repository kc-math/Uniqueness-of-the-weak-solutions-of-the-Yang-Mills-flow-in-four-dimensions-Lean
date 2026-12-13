import YangMillsUniqueness.Geometry.CoordinateCurvature
import YangMillsUniqueness.Gauge.ForcedMatrixEstimate
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.NoncommRing

/-!
# Gauge covariance for genuine smooth matrix connections on R4

The calculus and cancellation proofs adapt the corresponding portions of
ApproxYangMills/GaugeTransform.lean (2026-11-10 source snapshot). All spatial
derivatives here are actual Frechet derivatives. No supplied ring derivation,
inverse-derivative law, mixed-derivative law or curvature-covariance premise
is used. The final orthogonal specialization constructs the inverse gauge
as transpose and proves the Frobenius curvature-norm invariance.
-/

namespace YangMillsUniqueness.Geometry

noncomputable section

open scoped ContDiff
open Reuse

namespace CoordinateGauge

namespace Calculus

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing V] [InnerProductSpace ℝ V]

theorem contDiff_mul {f g : X → V} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => f x * g x) := by
  simpa only [Function.comp_def, realMultiplication_apply] using
    ((realMultiplication (V := V)).contDiff.comp hf).clm_apply hg

/-- Product differentiation over the real scalar structure actually used by
the connection coefficients and fibre inner product. -/
theorem directional_mul {f g : X → V} {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (w : X) :
    fderiv ℝ (fun y => f y * g y) x w =
      fderiv ℝ f x w * g x + f x * fderiv ℝ g x w := by
  have h := congrArg (fun L : X →L[ℝ] V => L w)
    ((realMultiplication (V := V)).fderiv_of_bilinear hf hg)
  simpa only [realMultiplication_apply, add_apply,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, add_comm] using h

/-- The inverse derivative follows by differentiating the pointwise inverse
identity, rather than being supplied as a gauge-calculus hypothesis. -/
theorem directional_inverse {u v : X → V}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (huv : ∀ x, u x * v x = 1) (hvu : ∀ x, v x * u x = 1)
    (x w : X) :
    fderiv ℝ v x w = -(v x * fderiv ℝ u x w * v x) := by
  have hzero : fderiv ℝ (fun y => v y * u y) x w = 0 := by
    rw [show (fun y => v y * u y) = (fun _ : X => (1 : V)) from funext hvu]
    simp
  rw [directional_mul (hv.differentiable (by simp) x)
    (hu.differentiable (by simp) x) w] at hzero
  have h := congrArg (fun z : V => z * v x) hzero
  simp only [add_mul, mul_assoc, huv, mul_one, zero_mul] at h
  simpa only [mul_assoc] using eq_neg_of_add_eq_zero_left h

/-- Actual mixed constant-direction derivatives commute for a smooth field. -/
theorem directional_commute {f : X → V} (hf : ContDiff ℝ ∞ f) (x w z : X) :
    fderiv ℝ (fun y => fderiv ℝ f y z) x w =
      fderiv ℝ (fun y => fderiv ℝ f y w) x z := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  rw [fderiv_clm_apply hdf (differentiableAt_const z),
    fderiv_clm_apply hdf (differentiableAt_const w)]
  have hsmooth : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  simpa using hf.contDiffAt.isSymmSndFDerivAt hsmooth w z

end Calculus

namespace Algebra

variable {V : Type*} [Ring V]

/-- Pointwise cancellation in the covariant derivative of a conjugated
zero-form. -/
theorem covariant_derivative (u v a ui φ φi : V)
    (huv : u * v = 1) :
    (-(v * ui * v) * φ * u + v * φi * u + v * φ * ui) +
        ⁅v * a * u + v * ui, v * φ * u⁆ = v * (φi + ⁅a, φ⁆) * u := by
  have hc (z : V) : u * (v * z) = z := by rw [← mul_assoc, huv, one_mul]
  simp only [Ring.lie_def, add_mul, mul_add, neg_mul, mul_neg,
    sub_eq_add_neg, mul_assoc, hc]
  abel

/-- The entire pointwise curvature cancellation, including the pure-gauge
terms, is a ring identity after the product and inverse rules. -/
theorem curvature (u v ai aj ui uj aij aji uij : V) (huv : u * v = 1) :
    ((-(v * ui * v) * aj + v * aij) * u + v * aj * ui +
      (-(v * ui * v) * uj + v * uij)) -
      ((-(v * uj * v) * ai + v * aji) * u + v * ai * uj +
        (-(v * uj * v) * ui + v * uij)) +
      ⁅v * ai * u + v * ui, v * aj * u + v * uj⁆ =
        v * (aij - aji + ⁅ai, aj⁆) * u := by
  have hc (z : V) : u * (v * z) = z := by rw [← mul_assoc, huv, one_mul]
  simp only [Ring.lie_def, add_mul, mul_add, neg_mul, mul_neg,
    sub_eq_add_neg, mul_assoc, hc]
  abel

end Algebra

variable {rank : ℕ}

/-- Gauge transformation `u⁻¹ A u + u⁻¹ du`, with the inverse represented by
the explicit field `v`. The two inverse identities are required in theorems. -/
def gaugeTransform (A : MatrixConnection rank) (u v : EuclideanFour → MatrixFiber rank) :
    MatrixConnection rank :=
  fun x i => v x * A x i * u x + v x * fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)

/-- Conjugation of an adjoint-valued zero-form by the same actual gauge. -/
def gaugeConjugate (u v φ : EuclideanFour → MatrixFiber rank) : EuclideanFour → MatrixFiber rank := fun x => v x * φ x * u x

/-- A smooth gauge transformation preserves smooth connection coefficients. -/
theorem contDiff_gaugeTransform
    (A : MatrixConnection rank) (u v : EuclideanFour → MatrixFiber rank)
    (hA : ∀ i, ContDiff ℝ ∞ (fun x => A x i))
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i : Fin 4) :
    ContDiff ℝ ∞ (fun x => gaugeTransform A u v x i) := by
  have hdu : ContDiff ℝ ∞ (fun x => fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) :=
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (Calculus.contDiff_mul
    (Calculus.contDiff_mul hv (hA i)) hu).add
      (Calculus.contDiff_mul hv hdu)

/-- Actual curvature gauge covariance, derived from the product rule,
the differentiated inverse identity and commuting mixed derivatives. -/
theorem curvature_gaugeTransform
    (A : MatrixConnection rank) (u v : EuclideanFour → MatrixFiber rank)
    (hA : ∀ i, ContDiff ℝ ∞ (fun x => A x i))
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (huv : ∀ x, u x * v x = 1) (hvu : ∀ x, v x * u x = 1)
    (x : EuclideanFour) (i j : Fin 4) :
    CoordinateCurvature.curvature (gaugeTransform A u v) x i j =
      v x * CoordinateCurvature.curvature A x i j * u x := by
  have hdu (l : Fin 4) : ContDiff ℝ ∞ (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 4) ℝ l)) :=
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdi (l m : Fin 4) :
      fderiv ℝ (fun y => gaugeTransform A u v y m) x (EuclideanSpace.basisFun (Fin 4) ℝ l) =
        ((-(v x * fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ l) * v x) * A x m +
          v x * fderiv ℝ (fun y => A y m) x (EuclideanSpace.basisFun (Fin 4) ℝ l)) * u x +
            v x * A x m * fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ l)) +
          (-(v x * fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ l) * v x) * fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ m) +
            v x * fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 4) ℝ m)) x (EuclideanSpace.basisFun (Fin 4) ℝ l)) := by
    unfold gaugeTransform
    rw [fderiv_fun_add
      ((Calculus.contDiff_mul
        (Calculus.contDiff_mul hv (hA m)) hu).differentiable (by simp) x)
      ((Calculus.contDiff_mul hv (hdu m)).differentiable (by simp) x)]
    simp only [add_apply]
    rw [Calculus.directional_mul
      ((Calculus.contDiff_mul hv (hA m)).differentiable (by simp) x)
      (hu.differentiable (by simp) x),
      Calculus.directional_mul (hv.differentiable (by simp) x)
        ((hA m).differentiable (by simp) x),
      Calculus.directional_mul (hv.differentiable (by simp) x)
        ((hdu m).differentiable (by simp) x),
      Calculus.directional_inverse hu hv huv hvu]
  simp only [CoordinateCurvature.curvature, CoordinateCurvature.derivativeArray, hdi]
  rw [Calculus.directional_commute hu x (EuclideanSpace.basisFun (Fin 4) ℝ j) (EuclideanSpace.basisFun (Fin 4) ℝ i)]
  exact Algebra.curvature (u x) (v x) (A x i) (A x j)
    (fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)) (fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ j))
    (fderiv ℝ (fun y => A y j) x (EuclideanSpace.basisFun (Fin 4) ℝ i))
    (fderiv ℝ (fun y => A y i) x (EuclideanSpace.basisFun (Fin 4) ℝ j))
    (fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 4) ℝ j)) x (EuclideanSpace.basisFun (Fin 4) ℝ i)) (huv x)

/-- For square real matrices a one-sided orthogonality identity is two-sided. -/
theorem orthogonal_inverse (Q : MatrixFiber rank)
    (hQ : Q * MatrixFiber.transpose Q = 1) : MatrixFiber.transpose Q * Q = 1 := by
  change MatrixFiber.toMatrix (MatrixFiber.transpose Q) * MatrixFiber.toMatrix Q = 1
  change MatrixFiber.toMatrix Q * MatrixFiber.toMatrix (MatrixFiber.transpose Q) = 1 at hQ
  exact mul_eq_one_comm.mp hQ

/-- The inverse of the actual orthogonal gauge is constructed as transpose. -/
def orthogonalGaugeTransform (A : MatrixConnection rank) (Q : EuclideanFour → MatrixFiber rank) :
    MatrixConnection rank := gaugeTransform A Q (fun x => MatrixFiber.transpose (Q x))

theorem contDiff_orthogonalGaugeTransform (A : MatrixConnection rank)
    (Q : EuclideanFour → MatrixFiber rank)
    (hA : ∀ i, ContDiff ℝ ∞ (fun x => A x i)) (hQ : ContDiff ℝ ∞ Q) (i : Fin 4) :
    ContDiff ℝ ∞ (fun x => orthogonalGaugeTransform A Q x i) :=
  contDiff_gaugeTransform A Q _ hA hQ (MatrixFiber.transposeL.contDiff.comp hQ) i

/-- Concrete smooth orthogonal-gauge curvature covariance. -/
theorem curvature_orthogonalGaugeTransform (A : MatrixConnection rank)
    (Q : EuclideanFour → MatrixFiber rank)
    (hA : ∀ i, ContDiff ℝ ∞ (fun x => A x i)) (hQ : ContDiff ℝ ∞ Q)
    (horth : ∀ x, Q x * MatrixFiber.transpose (Q x) = 1)
    (x : EuclideanFour) (i j : Fin 4) :
    CoordinateCurvature.curvature (orthogonalGaugeTransform A Q) x i j =
      MatrixFiber.transpose (Q x) * CoordinateCurvature.curvature A x i j * Q x :=
  curvature_gaugeTransform A Q _ hA hQ (MatrixFiber.transposeL.contDiff.comp hQ)
    horth (fun y => orthogonal_inverse (Q y) (horth y)) x i j

/-- The covariance identity preserves the actual Frobenius norm of every
curvature component, without a presumed conjugation-isometry hypothesis. -/
theorem norm_curvature_orthogonalGaugeTransform (A : MatrixConnection rank)
    (Q : EuclideanFour → MatrixFiber rank)
    (hA : ∀ i, ContDiff ℝ ∞ (fun x => A x i)) (hQ : ContDiff ℝ ∞ Q)
    (horth : ∀ x, Q x * MatrixFiber.transpose (Q x) = 1)
    (x : EuclideanFour) (i j : Fin 4) :
    ‖CoordinateCurvature.curvature (orthogonalGaugeTransform A Q) x i j‖ =
      ‖CoordinateCurvature.curvature A x i j‖ := by
  rw [curvature_orthogonalGaugeTransform A Q hA hQ horth]
  rw [Gauge.norm_right_mul_orthogonal _ (Q x) (horth x)]
  apply Gauge.norm_left_mul_orthogonal
  simpa only [MatrixFiber.transpose_transpose] using horth x

/-- Invariance of the ordinary Euclidean two-form square, including 1/2. -/
theorem curvature_energy_orthogonalGaugeTransform (A : MatrixConnection rank)
    (Q : EuclideanFour → MatrixFiber rank)
    (hA : ∀ i, ContDiff ℝ ∞ (fun x => A x i)) (hQ : ContDiff ℝ ∞ Q)
    (horth : ∀ x, Q x * MatrixFiber.transpose (Q x) = 1) (x : EuclideanFour) :
    CoordinateCurvature.twoFormNormSq (CoordinateCurvature.curvature (orthogonalGaugeTransform A Q) x) =
      CoordinateCurvature.twoFormNormSq (CoordinateCurvature.curvature A x) := by
  simp only [CoordinateCurvature.twoFormNormSq,
    norm_curvature_orthogonalGaugeTransform A Q hA hQ horth]

/-- Transpose commutes with the actual spatial Frechet derivative. -/
theorem directional_transpose (Q : EuclideanFour → MatrixFiber rank)
    (hQ : ContDiff ℝ ∞ Q) (x w : EuclideanFour) :
    fderiv ℝ (fun y => MatrixFiber.transpose (Q y)) x w =
      MatrixFiber.transpose (fderiv ℝ Q x w) := by
  have h := MatrixFiber.transposeL.hasFDerivAt.comp x ((hQ.differentiable (by simp) x).hasFDerivAt)
  have hv := congrArg (fun L : EuclideanFour →L[ℝ] MatrixFiber rank => L w) h.fderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, MatrixFiber.transposeL_apply] using hv

/-- Differentiating genuine orthogonality proves the pure-gauge coefficient
is skew symmetric; its Lie-algebra membership is a conclusion. -/
theorem pureGauge_skew (Q : EuclideanFour → MatrixFiber rank)
    (hQ : ContDiff ℝ ∞ Q)
    (horth : ∀ x, Q x * MatrixFiber.transpose (Q x) = 1) (x w : EuclideanFour) :
    MatrixFiber.transpose (MatrixFiber.transpose (Q x) * fderiv ℝ Q x w) =
      -(MatrixFiber.transpose (Q x) * fderiv ℝ Q x w) := by
  have hinv : (fun y => MatrixFiber.transpose (Q y) * Q y) = fun _ => (1 : MatrixFiber rank) :=
    funext (fun y => orthogonal_inverse (Q y) (horth y))
  have hz : fderiv ℝ (fun y => MatrixFiber.transpose (Q y) * Q y) x w = 0 := by
    rw [hinv]
    simp
  have hv : ContDiff ℝ ∞ (fun y => MatrixFiber.transpose (Q y)) :=
    MatrixFiber.transposeL.contDiff.comp hQ
  rw [Calculus.directional_mul
    (hv.differentiable (by simp) x)
    (hQ.differentiable (by simp) x), directional_transpose Q hQ] at hz
  rw [MatrixFiber.transpose_mul, MatrixFiber.transpose_transpose]
  exact eq_neg_of_add_eq_zero_left hz

/-- An orthogonal gauge preserves the actual skew-matrix connection class. -/
theorem orthogonalGaugeTransform_skew (A : MatrixConnection rank)
    (Q : EuclideanFour → MatrixFiber rank) (hQ : ContDiff ℝ ∞ Q)
    (horth : ∀ x, Q x * MatrixFiber.transpose (Q x) = 1)
    (hskew : ∀ x i, MatrixFiber.transpose (A x i) = -(A x i))
    (x : EuclideanFour) (i : Fin 4) :
    MatrixFiber.transpose (orthogonalGaugeTransform A Q x i) =
      -(orthogonalGaugeTransform A Q x i) := by
  unfold orthogonalGaugeTransform gaugeTransform
  rw [MatrixFiber.transpose_add, pureGauge_skew Q hQ horth,
    MatrixFiber.transpose_mul, MatrixFiber.transpose_mul,
    MatrixFiber.transpose_transpose, hskew]
  simp only [mul_neg, neg_mul, neg_add_rev, mul_assoc, add_comm]

end CoordinateGauge

end

end YangMillsUniqueness.Geometry
