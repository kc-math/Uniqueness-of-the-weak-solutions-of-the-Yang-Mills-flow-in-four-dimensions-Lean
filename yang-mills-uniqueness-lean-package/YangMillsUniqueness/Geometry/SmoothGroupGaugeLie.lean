import YangMillsUniqueness.Geometry.CoordinateGauge
import YangMillsUniqueness.Geometry.ClosedMatrixLie

/-!
# Actual Lie membership of smooth proper-group gauge transformations

The logarithmic spatial derivative belongs to the actual Lie algebra by
differentiating a genuine group-valued curve through the identity. This
identifies the transformed connection's proper Lie values pointwise.
-/

namespace YangMillsUniqueness.Geometry.SmoothGroupGaugeLie
noncomputable section
open CoordinateCurvature CoordinateGauge
open scoped Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {rank : ℕ} (G : ClosedMatrixGroup rank)

theorem logarithmic_derivative_mem (Q : EuclideanFour → MatrixFiber rank)
    (hQ : Differentiable ℝ Q) (hG : ∀ x, Q x ∈ G.carrier) (x v : EuclideanFour) :
    MatrixFiber.transpose (Q x)*fderiv ℝ Q x v ∈ G.lie := by
  let f := fun t : ℝ => MatrixFiber.transpose (Q x)*Q (x+t • v)
  have hline : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa only [zero_add,one_smul, Pi.add_def] using
      (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id' (0 : ℝ)).smul_const v)
  have hcomp : HasDerivAt (fun t : ℝ => Q (x+t • v)) (fderiv ℝ Q x v) 0 := by
    have hQ' : HasFDerivAt Q (fderiv ℝ Q x) (x+(0 : ℝ) • v) := by
      simpa only [zero_smul,add_zero] using (hQ x).hasFDerivAt
    exact hQ'.comp_hasDerivAt 0 hline
  have hf : HasDerivAt f (MatrixFiber.transpose (Q x)*fderiv ℝ Q x v) 0 := by
    simpa only [f,zero_mul,zero_add, Pi.mul_def] using
      (hasDerivAt_const (0 : ℝ) (MatrixFiber.transpose (Q x))).mul hcomp
  exact G.tangent_generates hf (by
    change MatrixFiber.transpose (Q x)*Q (x+0 • v)=1
    simpa only [zero_smul,add_zero] using G.left_inverse (hG x))
      (fun t => G.mul_mem (G.transpose_mem (hG x)) (hG (x+t • v)))

theorem transformed_mem (A : MatrixConnection rank) (Q : EuclideanFour → MatrixFiber rank)
    (hA : ∀ x i, A x i ∈ G.lie) (hQ : Differentiable ℝ Q) (hG : ∀ x, Q x ∈ G.carrier)
    (x : EuclideanFour) (i : Fin 4) : orthogonalGaugeTransform A Q x i ∈ G.lie := by
  apply G.lie.add_mem
  · simpa only [ClosedMatrixGroup.conjugate,MatrixFiber.transpose_transpose] using
      G.conjugate_mem (G.transpose_mem (hG x)) (hA x i)
  · exact logarithmic_derivative_mem G Q hQ hG x _

end
end YangMillsUniqueness.Geometry.SmoothGroupGaugeLie
