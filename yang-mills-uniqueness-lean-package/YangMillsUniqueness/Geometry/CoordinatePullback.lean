import YangMillsUniqueness.Geometry.CoordinateGauge
import YangMillsUniqueness.Geometry.ClosedMatrixLie

/-!
# Actual nonlinear coordinate pullback of matrix connections

The Jacobian and Hessian below are genuine Frechet derivatives. The
curvature tensor law follows from the actual chain rule, symmetry of
mixed derivatives and bilinearity of the matrix commutator. A coordinate
map need not be invertible for this identity. Manifold chart and weak
bundle realization are separate tasks.
-/

namespace YangMillsUniqueness.Geometry.CoordinatePullback
noncomputable section
open CoordinateCurvature
open scoped ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {rank : ℕ}

def jacobian (Φ : EuclideanFour → EuclideanFour) (x : EuclideanFour) (i a : Fin 4) : ℝ :=
  fderiv ℝ (fun y => Φ y a) x (EuclideanSpace.basisFun (Fin 4) ℝ i)

def connection (Φ : EuclideanFour → EuclideanFour) (A : MatrixConnection rank) :
    MatrixConnection rank := fun x i => ∑ a, jacobian Φ x i a • A (Φ x) a

theorem jacobian_eq (Φ : EuclideanFour → EuclideanFour)
    (hΦ : Differentiable ℝ Φ) (x : EuclideanFour) (i a : Fin 4) :
    jacobian Φ x i a=(fderiv ℝ Φ x (EuclideanSpace.basisFun (Fin 4) ℝ i)) a := by
  have hd := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) a).hasFDerivAt.comp x
    (hΦ x).hasFDerivAt
  exact congrArg (fun L : EuclideanFour →L[ℝ] ℝ => L (EuclideanSpace.basisFun (Fin 4) ℝ i)) hd.fderiv

theorem contDiff_jacobian (Φ : EuclideanFour → EuclideanFour)
    (hΦ : ContDiff ℝ ∞ Φ) (i a : Fin 4) :
    ContDiff ℝ ∞ (fun x => jacobian Φ x i a) :=
  (((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) a).contDiff.comp hΦ).fderiv_right
    (m := ∞) (by simp)).clm_apply contDiff_const

theorem contDiff_connection (Φ : EuclideanFour → EuclideanFour) (A : MatrixConnection rank)
    (hΦ : ContDiff ℝ ∞ Φ) (hA : ∀ a, ContDiff ℝ ∞ (fun x => A x a)) (i : Fin 4) :
    ContDiff ℝ ∞ (fun x => connection Φ A x i) := by
  apply ContDiff.sum
  intro a _
  exact (contDiff_jacobian Φ hΦ i a).smul ((hA a).comp hΦ)

theorem derivative_comp (Φ : EuclideanFour → EuclideanFour) (A : MatrixConnection rank)
    (hΦ : Differentiable ℝ Φ) (hA : ∀ a, Differentiable ℝ (fun x => A x a))
    (x : EuclideanFour) (i a : Fin 4) :
    fderiv ℝ (fun y => A (Φ y) a) x (EuclideanSpace.basisFun (Fin 4) ℝ i)=
      ∑ b, jacobian Φ x i b • derivativeArray A (Φ x) b a := by
  have hd := ((hA a (Φ x)).hasFDerivAt.comp x (hΦ x).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => A (Φ y) a) x=_ at hd
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply]
  have he : (∑ b, (fderiv ℝ Φ x (EuclideanSpace.basisFun (Fin 4) ℝ i)) b •
      EuclideanSpace.basisFun (Fin 4) ℝ b)=fderiv ℝ Φ x (EuclideanSpace.basisFun (Fin 4) ℝ i) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr _
  rw [← he,map_sum]
  simp only [map_smul,derivativeArray,jacobian_eq Φ hΦ]

theorem mixed_jacobian (Φ : EuclideanFour → EuclideanFour)
    (hΦ : ContDiff ℝ ∞ Φ) (x : EuclideanFour) (i j a : Fin 4) :
    fderiv ℝ (fun y => jacobian Φ y j a) x (EuclideanSpace.basisFun (Fin 4) ℝ i)=
      fderiv ℝ (fun y => jacobian Φ y i a) x (EuclideanSpace.basisFun (Fin 4) ℝ j) :=
  CoordinateGauge.Calculus.directional_commute
    ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) a).contDiff.comp hΦ) x
    (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)

theorem derivative_connection (Φ : EuclideanFour → EuclideanFour) (A : MatrixConnection rank)
    (hΦ : ContDiff ℝ ∞ Φ) (hA : ∀ a, ContDiff ℝ ∞ (fun x => A x a))
    (x : EuclideanFour) (i j : Fin 4) :
    derivativeArray (connection Φ A) x i j=
      (∑ a, ∑ b, (jacobian Φ x i a*jacobian Φ x j b) • derivativeArray A (Φ x) a b)+
      ∑ a, fderiv ℝ (fun y => jacobian Φ y j a) x
        (EuclideanSpace.basisFun (Fin 4) ℝ i) • A (Φ x) a := by
  have hd (a : Fin 4) : DifferentiableAt ℝ
      (fun y => jacobian Φ y j a • A (Φ y) a) x :=
    ((contDiff_jacobian Φ hΦ j a).smul ((hA a).comp hΦ)).differentiable (by simp) x
  have ht (a : Fin 4) :
      fderiv ℝ (fun y => jacobian Φ y j a • A (Φ y) a) x
        (EuclideanSpace.basisFun (Fin 4) ℝ i)=
      jacobian Φ x j a • fderiv ℝ (fun y => A (Φ y) a) x
        (EuclideanSpace.basisFun (Fin 4) ℝ i)+
      fderiv ℝ (fun y => jacobian Φ y j a) x
        (EuclideanSpace.basisFun (Fin 4) ℝ i) • A (Φ x) a := by
    have hh := fderiv_fun_smul ((contDiff_jacobian Φ hΦ j a).differentiable (by simp) x)
      (((hA a).comp hΦ).differentiable (by simp) x)
    change fderiv ℝ (fun y => jacobian Φ y j a • A (Φ y) a) x=_ at hh
    exact congrArg (fun L : EuclideanFour →L[ℝ] MatrixFiber rank =>
      L (EuclideanSpace.basisFun (Fin 4) ℝ i)) hh
  change fderiv ℝ (fun y => ∑ a, jacobian Φ y j a • A (Φ y) a) x
    (EuclideanSpace.basisFun (Fin 4) ℝ i)=_
  rw [fderiv_fun_sum (fun a _ => hd a)]
  simp only [sum_apply]
  simp_rw [ht,
    derivative_comp Φ A (hΦ.differentiable (by simp)) (fun a => (hA a).differentiable (by simp)),
    Finset.sum_add_distrib,Finset.smul_sum,smul_smul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm]

theorem commutator_connection (Φ : EuclideanFour → EuclideanFour) (A : MatrixConnection rank)
    (x : EuclideanFour) (i j : Fin 4) :
    ⁅connection Φ A x i,connection Φ A x j⁆=
      ∑ a, ∑ b, (jacobian Φ x i a*jacobian Φ x j b) • ⁅A (Φ x) a,A (Φ x) b⁆ := by
  change (Reuse.realCommutator (V := MatrixFiber rank)) (∑ a,_) (∑ b,_)=_
  simp only [map_sum,sum_apply,map_smul,smul_apply,
    Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm]
  rfl

theorem curvature_connection (Φ : EuclideanFour → EuclideanFour) (A : MatrixConnection rank)
    (hΦ : ContDiff ℝ ∞ Φ) (hA : ∀ a, ContDiff ℝ ∞ (fun x => A x a))
    (x : EuclideanFour) (i j : Fin 4) :
    curvature (connection Φ A) x i j=
      ∑ a, ∑ b, (jacobian Φ x i a*jacobian Φ x j b) • curvature A (Φ x) a b := by
  have he : (∑ a, fderiv ℝ (fun y => jacobian Φ y j a) x
      (EuclideanSpace.basisFun (Fin 4) ℝ i) • A (Φ x) a)=
      ∑ a, fderiv ℝ (fun y => jacobian Φ y i a) x
        (EuclideanSpace.basisFun (Fin 4) ℝ j) • A (Φ x) a := by
    simp only [mixed_jacobian Φ hΦ x i j]
  have hs : (∑ a, ∑ b, (jacobian Φ x j a*jacobian Φ x i b) • derivativeArray A (Φ x) a b)=
      ∑ a, ∑ b, (jacobian Φ x i a*jacobian Φ x j b) • derivativeArray A (Φ x) b a := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_comm]
  rw [curvature,derivative_connection Φ A hΦ hA,derivative_connection Φ A hΦ hA,
    commutator_connection,he,hs]
  simp only [curvature,smul_add,smul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  abel

theorem connection_mem_lie (G : ClosedMatrixGroup rank) (Φ : EuclideanFour → EuclideanFour)
    (A : MatrixConnection rank) (hA : ∀ x a, A x a∈G.lie) (x : EuclideanFour) (i : Fin 4) :
    connection Φ A x i∈G.lie :=
  G.lie.sum_mem fun a _ => G.lie.smul_mem _ (hA (Φ x) a)

end
end YangMillsUniqueness.Geometry.CoordinatePullback
