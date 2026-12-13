import YangMillsUniqueness.Geometry.CoordinateCovariant

/-!
# Bianchi identity for actual smooth coordinate connections

The curvature and covariant derivative are the existing functions formed
from genuine Frechet derivatives on Euclidean four-space. The cyclic
Bianchi identity is derived from product differentiation, symmetry of
actual second derivatives, and matrix-ring cancellation. No Bianchi or
mixed-derivative identity is an input. This is a smooth flat-coordinate
identity; it does not construct weak bundle derivatives or integration by
parts on a curved manifold.
-/

namespace YangMillsUniqueness.Geometry

noncomputable section

open scoped ContDiff
open CoordinateGauge

namespace CoordinateBianchi

variable {rank : ℕ}

/-- The actual directional derivative satisfies the commutator product rule. -/
theorem directional_commutator
    {f g : EuclideanFour → MatrixFiber rank} {x : EuclideanFour}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (w : EuclideanFour) :
    fderiv ℝ (fun y => ⁅f y, g y⁆) x w =
      ⁅fderiv ℝ f x w, g x⁆ + ⁅f x, fderiv ℝ g x w⁆ := by
  simp only [Ring.lie_def]
  have hfg : DifferentiableAt ℝ (fun y => f y * g y) x :=
    ((Reuse.realMultiplication (V := MatrixFiber rank)).differentiableAt.comp x hf).clm_apply hg
  have hgf : DifferentiableAt ℝ (fun y => g y * f y) x :=
    ((Reuse.realMultiplication (V := MatrixFiber rank)).differentiableAt.comp x hg).clm_apply hf
  rw [fderiv_fun_sub hfg hgf, sub_apply,
    Calculus.directional_mul hf hg, Calculus.directional_mul hg hf]
  abel

/-- Differentiating the genuine curvature, retaining its actual second
spatial derivatives. -/
theorem directional_curvature (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ ∞ (fun x => A x i))
    (x : EuclideanFour) (i j k : Fin 4) :
    fderiv ℝ (fun y => CoordinateCurvature.curvature A y j k) x
        (EuclideanSpace.basisFun (Fin 4) ℝ i) =
      fderiv ℝ (fun y => CoordinateCurvature.derivativeArray A y j k) x
        (EuclideanSpace.basisFun (Fin 4) ℝ i) -
      fderiv ℝ (fun y => CoordinateCurvature.derivativeArray A y k j) x
        (EuclideanSpace.basisFun (Fin 4) ℝ i) +
      ⁅CoordinateCurvature.derivativeArray A x i j, A x k⁆ +
      ⁅A x j, CoordinateCurvature.derivativeArray A x i k⁆ := by
  have hd (a b : Fin 4) : DifferentiableAt ℝ
      (fun y => CoordinateCurvature.derivativeArray A y a b) x :=
    (((hA b).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable
      (by simp) x
  have hc : DifferentiableAt ℝ (fun y => ⁅A y j, A y k⁆) x :=
    ((Calculus.contDiff_mul (hA j) (hA k)).sub
      (Calculus.contDiff_mul (hA k) (hA j))).differentiable (by simp) x
  unfold CoordinateCurvature.curvature
  rw [fderiv_fun_add ((hd j k).fun_sub (hd k j)) hc,
    fderiv_fun_sub (hd j k) (hd k j)]
  simp only [add_apply, sub_apply]
  rw [directional_commutator ((hA j).differentiable (by simp) x)
    ((hA k).differentiable (by simp) x)]
  simp only [CoordinateCurvature.derivativeArray]
  abel

/-- The covariant exterior derivative of genuine smooth curvature vanishes.
The repeated-index cases are included. -/
theorem bianchi (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ ∞ (fun x => A x i))
    (x : EuclideanFour) (i j k : Fin 4) :
    CoordinateCovariant.derivative A (fun y => CoordinateCurvature.curvature A y j k) x i +
      CoordinateCovariant.derivative A (fun y => CoordinateCurvature.curvature A y k i) x j +
      CoordinateCovariant.derivative A (fun y => CoordinateCurvature.curvature A y i j) x k = 0 := by
  unfold CoordinateCovariant.derivative
  rw [directional_curvature A hA x i j k, directional_curvature A hA x j k i,
    directional_curvature A hA x k i j]
  simp only [CoordinateCurvature.curvature, CoordinateCurvature.derivativeArray]
  rw [Calculus.directional_commute (hA k) x
      (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j),
    Calculus.directional_commute (hA i) x
      (EuclideanSpace.basisFun (Fin 4) ℝ j) (EuclideanSpace.basisFun (Fin 4) ℝ k),
    Calculus.directional_commute (hA j) x
      (EuclideanSpace.basisFun (Fin 4) ℝ k) (EuclideanSpace.basisFun (Fin 4) ℝ i)]
  simp only [Ring.lie_def]
  noncomm_ring

end CoordinateBianchi

end

end YangMillsUniqueness.Geometry
