import YangMillsUniqueness.Geometry.CoordinateGauge
import YangMillsUniqueness.Geometry.CompactSupportHodge

/-!
# Joint smoothness of the actual spatial gauge transformation

The spatial derivative in a parameter-dependent gauge is identified with
the full derivative applied to a spatial vector. Consequently the literal
transformed coefficients are jointly smooth, not merely smooth separately
for each parameter. No parameter-dependent ODE theorem is used.
-/

namespace YangMillsUniqueness.Geometry.JointSmoothGaugeTransform
noncomputable section
open CoordinateCurvature CoordinateGauge
open scoped ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {rank : ℕ}

theorem spatial_fderiv (Q : P × EuclideanFour → MatrixFiber rank)
    (hQ : Differentiable ℝ Q) (z : P × EuclideanFour) (v : EuclideanFour) :
    fderiv ℝ (fun x => Q (z.1,x)) z.2 v = fderiv ℝ Q z (0,v) := by
  have hI : HasFDerivAt (fun x : EuclideanFour => (z.1,x))
      (ContinuousLinearMap.inr ℝ P EuclideanFour) z.2 :=
    (hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have h := (hQ z).hasFDerivAt.comp z.2 hI
  exact congrArg (fun L : EuclideanFour →L[ℝ] MatrixFiber rank => L v) h.fderiv

theorem contDiff_spatial_fderiv (Q : P × EuclideanFour → MatrixFiber rank)
    (hQ : ContDiff ℝ ∞ Q) (v : EuclideanFour) :
    ContDiff ℝ ∞ (fun z : P × EuclideanFour => fderiv ℝ (fun x => Q (z.1,x)) z.2 v) := by
  have he : (fun z : P × EuclideanFour => fderiv ℝ (fun x => Q (z.1,x)) z.2 v) =
      (fun z => fderiv ℝ Q z (0,v)) := funext fun z => spatial_fderiv Q (hQ.differentiable (by simp)) z v
  rw [he]
  exact (hQ.fderiv_right (by simp)).clm_apply contDiff_const

theorem contDiff_coefficients
    (A : P → MatrixConnection rank) (Q : P → EuclideanFour → MatrixFiber rank)
    (hA : ∀ i, ContDiff ℝ ∞ (fun z : P × EuclideanFour => A z.1 z.2 i))
    (hQ : ContDiff ℝ ∞ (fun z : P × EuclideanFour => Q z.1 z.2)) (i : Fin 4) :
    ContDiff ℝ ∞ (fun z : P × EuclideanFour => orthogonalGaugeTransform (A z.1) (Q z.1) z.2 i) := by
  have hT : ContDiff ℝ ∞ (fun z : P × EuclideanFour => MatrixFiber.transpose (Q z.1 z.2)) :=
    MatrixFiber.transposeL.contDiff.comp hQ
  exact (Calculus.contDiff_mul (Calculus.contDiff_mul hT (hA i)) hQ).add
    (Calculus.contDiff_mul hT
      (contDiff_spatial_fderiv (fun z => Q z.1 z.2) hQ (EuclideanSpace.basisFun (Fin 4) ℝ i)))

theorem contDiff_divergence (A : P → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ ∞ (fun z : P × EuclideanFour => A z.1 z.2 i)) :
    ContDiff ℝ ∞ (fun z : P × EuclideanFour => CompactSupportHodge.divergence (A z.1) z.2) := by
  apply ContDiff.sum
  intro i _
  exact contDiff_spatial_fderiv (fun z => A z.1 z.2 i) (hA i) (EuclideanSpace.basisFun (Fin 4) ℝ i)

end
end YangMillsUniqueness.Geometry.JointSmoothGaugeTransform
