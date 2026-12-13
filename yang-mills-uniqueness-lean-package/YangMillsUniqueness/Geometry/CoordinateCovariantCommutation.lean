import YangMillsUniqueness.Geometry.CoordinateBianchi

/-! Actual smooth covariant second-derivative commutation. The second
ordinary derivatives cancel by their proved Frechet symmetry; the
remaining terms are the literal curvature commutator. -/
namespace YangMillsUniqueness.Geometry.CoordinateCovariantCommutation
noncomputable section
open CoordinateGauge
open scoped ContDiff
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ}

theorem smooth (A : MatrixConnection rank)
    (hA : ∀ k,ContDiff ℝ (⊤ : ℕ∞) (fun x => A x k))
    (s : EuclideanFour → MatrixFiber rank) (hs : ContDiff ℝ (⊤ : ℕ∞) s)
    (x : EuclideanFour) (i j : Fin 4) :
    CoordinateCovariant.derivative A (fun y => CoordinateCovariant.derivative A s y j) x i-
      CoordinateCovariant.derivative A (fun y => CoordinateCovariant.derivative A s y i) x j=
        ⁅CoordinateCurvature.curvature A x i j,s x⁆ := by
  have hd (k : Fin 4) : DifferentiableAt ℝ
      (fun y => fderiv ℝ s y (EuclideanSpace.basisFun (Fin 4) ℝ k)) x :=
    (((hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)) x
  have hb (k : Fin 4) : DifferentiableAt ℝ (fun y => ⁅A y k,s y⁆) x :=
    ((Calculus.contDiff_mul (hA k) hs).sub (Calculus.contDiff_mul hs (hA k))).differentiable (by simp) x
  unfold CoordinateCovariant.derivative
  rw [fderiv_fun_add (hd j) (hb j),fderiv_fun_add (hd i) (hb i)]
  simp only [add_apply]
  rw [CoordinateBianchi.directional_commutator ((hA j).differentiable (by simp) x) (hs.differentiable (by simp) x),
    CoordinateBianchi.directional_commutator ((hA i).differentiable (by simp) x) (hs.differentiable (by simp) x),
    Calculus.directional_commute hs x (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)]
  simp only [CoordinateCurvature.curvature,CoordinateCurvature.derivativeArray,Ring.lie_def]
  noncomm_ring

end
end YangMillsUniqueness.Geometry.CoordinateCovariantCommutation
