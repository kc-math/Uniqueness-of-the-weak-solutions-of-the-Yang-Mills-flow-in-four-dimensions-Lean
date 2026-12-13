import YangMillsUniqueness.Geometry.CoordinatePullback

/-!
# Actual curvature pullback under coordinate maps smooth on open sets

All derivatives are the existing genuine Frechet Jacobian and curvature
definitions. Local smoothness at the point suffices for the chain rule
and symmetry of second derivatives. Consequently no globally smooth
extension of an actual chart transition is required.
-/

namespace YangMillsUniqueness.Geometry.LocalCoordinatePullback

noncomputable section
open CoordinateCurvature CoordinatePullback
open scoped ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {rank : ℕ}

theorem jacobian_eq_at (Φ : EuclideanFour → EuclideanFour) (x : EuclideanFour)
    (hΦ : DifferentiableAt ℝ Φ x) (i a : Fin 4) :
    jacobian Φ x i a = (fderiv ℝ Φ x (EuclideanSpace.basisFun (Fin 4) ℝ i)) a := by
  have hd := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) a).hasFDerivAt.comp x hΦ.hasFDerivAt
  exact congrArg (fun L : EuclideanFour →L[ℝ] ℝ => L (EuclideanSpace.basisFun (Fin 4) ℝ i)) hd.fderiv

theorem contDiffAt_jacobian (Φ : EuclideanFour → EuclideanFour) (x : EuclideanFour)
    (hΦ : ContDiffAt ℝ ∞ Φ x) (i a : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => jacobian Φ y i a) x :=
  ((((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) a).contDiff.contDiffAt).comp x hΦ).fderiv_right
    (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem contDiffAt_connection (Φ : EuclideanFour → EuclideanFour) (A : MatrixConnection rank)
    (x : EuclideanFour) (hΦ : ContDiffAt ℝ ∞ Φ x)
    (hA : ∀ a, ContDiffAt ℝ ∞ (fun y => A y a) (Φ x)) (i : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => connection Φ A y i) x := by
  apply ContDiffAt.sum
  intro a _
  exact (contDiffAt_jacobian Φ x hΦ i a).smul ((hA a).comp x hΦ)

theorem derivative_comp_at (Φ : EuclideanFour → EuclideanFour) (A : MatrixConnection rank)
    (x : EuclideanFour) (hΦ : DifferentiableAt ℝ Φ x)
    (hA : ∀ a, DifferentiableAt ℝ (fun y => A y a) (Φ x)) (i a : Fin 4) :
    fderiv ℝ (fun y => A (Φ y) a) x (EuclideanSpace.basisFun (Fin 4) ℝ i) =
      ∑ b, jacobian Φ x i b • derivativeArray A (Φ x) b a := by
  have hd := ((hA a).hasFDerivAt.comp x hΦ.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => A (Φ y) a) x = _ at hd
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply]
  have he : (∑ b, (fderiv ℝ Φ x (EuclideanSpace.basisFun (Fin 4) ℝ i)) b •
      EuclideanSpace.basisFun (Fin 4) ℝ b) = fderiv ℝ Φ x (EuclideanSpace.basisFun (Fin 4) ℝ i) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr _
  rw [← he, map_sum]
  simp only [map_smul, derivativeArray, jacobian_eq_at Φ x hΦ]

theorem mixed_jacobian_at (Φ : EuclideanFour → EuclideanFour) (x : EuclideanFour)
    (hΦ : ContDiffAt ℝ ∞ Φ x) (i j a : Fin 4) :
    fderiv ℝ (fun y => jacobian Φ y j a) x (EuclideanSpace.basisFun (Fin 4) ℝ i) =
      fderiv ℝ (fun y => jacobian Φ y i a) x (EuclideanSpace.basisFun (Fin 4) ℝ j) := by
  have hf : ContDiffAt ℝ ∞ (fun y => Φ y a) x :=
    ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) a).contDiff.contDiffAt).comp x hΦ
  have hdf : DifferentiableAt ℝ (fderiv ℝ (fun y => Φ y a)) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  change fderiv ℝ (fun y => fderiv ℝ (fun z => Φ z a) y
      (EuclideanSpace.basisFun (Fin 4) ℝ j)) x (EuclideanSpace.basisFun (Fin 4) ℝ i) =
    fderiv ℝ (fun y => fderiv ℝ (fun z => Φ z a) y
      (EuclideanSpace.basisFun (Fin 4) ℝ i)) x (EuclideanSpace.basisFun (Fin 4) ℝ j)
  rw [fderiv_clm_apply hdf (differentiableAt_const _),
    fderiv_clm_apply hdf (differentiableAt_const _)]
  have hsmooth : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  simpa using hf.isSymmSndFDerivAt hsmooth
    (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)

theorem derivative_connection_at (Φ : EuclideanFour → EuclideanFour) (A : MatrixConnection rank)
    (x : EuclideanFour) (hΦ : ContDiffAt ℝ ∞ Φ x)
    (hA : ∀ a, ContDiffAt ℝ ∞ (fun y => A y a) (Φ x)) (i j : Fin 4) :
    derivativeArray (connection Φ A) x i j =
      (∑ a, ∑ b, (jacobian Φ x i a * jacobian Φ x j b) • derivativeArray A (Φ x) a b) +
      ∑ a, fderiv ℝ (fun y => jacobian Φ y j a) x
        (EuclideanSpace.basisFun (Fin 4) ℝ i) • A (Φ x) a := by
  have hd (a : Fin 4) : DifferentiableAt ℝ
      (fun y => jacobian Φ y j a • A (Φ y) a) x :=
    ((contDiffAt_jacobian Φ x hΦ j a).smul ((hA a).comp x hΦ)).differentiableAt (by simp)
  have ht (a : Fin 4) :
      fderiv ℝ (fun y => jacobian Φ y j a • A (Φ y) a) x
        (EuclideanSpace.basisFun (Fin 4) ℝ i) =
      jacobian Φ x j a • fderiv ℝ (fun y => A (Φ y) a) x
        (EuclideanSpace.basisFun (Fin 4) ℝ i) +
      fderiv ℝ (fun y => jacobian Φ y j a) x
        (EuclideanSpace.basisFun (Fin 4) ℝ i) • A (Φ x) a := by
    have hh := fderiv_fun_smul ((contDiffAt_jacobian Φ x hΦ j a).differentiableAt (by simp))
      (((hA a).comp x hΦ).differentiableAt (by simp))
    change fderiv ℝ (fun y => jacobian Φ y j a • A (Φ y) a) x = _ at hh
    exact congrArg (fun L : EuclideanFour →L[ℝ] MatrixFiber rank =>
      L (EuclideanSpace.basisFun (Fin 4) ℝ i)) hh
  change fderiv ℝ (fun y => ∑ a, jacobian Φ y j a • A (Φ y) a) x
    (EuclideanSpace.basisFun (Fin 4) ℝ i) = _
  rw [fderiv_fun_sum (fun a _ => hd a)]
  simp only [sum_apply]
  simp_rw [ht, derivative_comp_at Φ A x (hΦ.differentiableAt (by simp))
    (fun a => (hA a).differentiableAt (by simp)),
    Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm]

/-- Actual pointwise curvature covariance requires only smooth germs at x and Φ(x). -/
theorem curvature_connection_at (Φ : EuclideanFour → EuclideanFour) (A : MatrixConnection rank)
    (x : EuclideanFour) (hΦ : ContDiffAt ℝ ∞ Φ x)
    (hA : ∀ a, ContDiffAt ℝ ∞ (fun y => A y a) (Φ x)) (i j : Fin 4) :
    curvature (connection Φ A) x i j =
      ∑ a, ∑ b, (jacobian Φ x i a * jacobian Φ x j b) • curvature A (Φ x) a b := by
  have he : (∑ a, fderiv ℝ (fun y => jacobian Φ y j a) x
      (EuclideanSpace.basisFun (Fin 4) ℝ i) • A (Φ x) a) =
      ∑ a, fderiv ℝ (fun y => jacobian Φ y i a) x
        (EuclideanSpace.basisFun (Fin 4) ℝ j) • A (Φ x) a := by
    simp only [mixed_jacobian_at Φ x hΦ i j]
  have hs : (∑ a, ∑ b, (jacobian Φ x j a * jacobian Φ x i b) • derivativeArray A (Φ x) a b) =
      ∑ a, ∑ b, (jacobian Φ x i a * jacobian Φ x j b) • derivativeArray A (Φ x) b a := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_comm]
  rw [curvature, derivative_connection_at Φ A x hΦ hA,
    derivative_connection_at Φ A x hΦ hA, commutator_connection, he, hs]
  simp only [curvature, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

/-- Actual smooth coordinate transitions on open chart domains obey the curvature law,
without any globally smooth extension assumption. -/
theorem curvature_connection_on (Φ : EuclideanFour → EuclideanFour) (A : MatrixConnection rank)
    {U V : Set EuclideanFour} (hU : IsOpen U) (hV : IsOpen V)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hA : ∀ a, ContDiffOn ℝ ∞ (fun y => A y a) V)
    (hmap : Set.MapsTo Φ U V) {x : EuclideanFour} (hx : x ∈ U) (i j : Fin 4) :
    curvature (connection Φ A) x i j =
      ∑ a, ∑ b, (jacobian Φ x i a * jacobian Φ x j b) • curvature A (Φ x) a b :=
  curvature_connection_at Φ A x (hΦ.contDiffAt (hU.mem_nhds hx))
    (fun a => (hA a).contDiffAt (hV.mem_nhds (hmap hx))) i j

end
end YangMillsUniqueness.Geometry.LocalCoordinatePullback
