import YangMillsUniqueness.Geometry.ChristoffelKoszulAlgebra
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Lowering the explicitly defined Christoffel symbol by the genuine
invertible metric recovers its Koszul first-kind coefficient. -/

namespace YangMillsUniqueness.Geometry.ChristoffelLowering
noncomputable section
open ChristoffelKoszulAlgebra MetricChristoffelCurvature
open scoped BigOperators
set_option maxHeartbeats 1500000

theorem inverse_formula (g : MetricField) (x : EuclideanFour) (i j : I) :
    (fun k => christoffel g x k i j) =
      (g x)⁻¹.mulVec (fun l => koszul (metricDerivative g x) i j l) := by
  funext k
  simp only [christoffel, Matrix.mulVec, dotProduct, koszul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem lower (g : MetricField) (x : EuclideanFour) (hg : IsUnit (g x).det) (i j : I) :
    (g x).mulVec (fun k => christoffel g x k i j) = fun l => koszul (metricDerivative g x) i j l := by
  rw [inverse_formula, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hg, Matrix.one_mulVec]

theorem lower_of_posDef (g : MetricField) (x : EuclideanFour) (hg : (g x).PosDef) (i j : I) :
    (g x).mulVec (fun k => christoffel g x k i j) = fun l => koszul (metricDerivative g x) i j l :=
  lower g x (isUnit_iff_ne_zero.mpr hg.det_pos.ne') i j

end
end YangMillsUniqueness.Geometry.ChristoffelLowering
