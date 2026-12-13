import YangMillsUniqueness.Spatial.GlobalSobolevScalarOperator
import YangMillsUniqueness.Analysis.HilbertTripleDuality

/-! Actual bounded smooth scalar multiplication has a compatible H1
lift and a symmetric L2 action. The pivot intertwining used in weighted
weak time testing follows from literal L2 representatives. -/
namespace YangMillsUniqueness.Spatial.ScalarSobolevDuality
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} (d : GlobalSmoothScalarProduct.Data)

theorem value_lift (z : GlobalSobolevGraph.Space rank) :
    GlobalSobolevGraph.value (GlobalSobolevScalarOperator.operator d z)=
      GlobalSmoothScalarProduct.value d (GlobalSobolevGraph.value z) := rfl

theorem value_symmetric (q v : GlobalSobolevGraph.Value rank) :
    inner ℝ (GlobalSmoothScalarProduct.value d q) v=inner ℝ q (GlobalSmoothScalarProduct.value d v) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [GlobalSmoothScalarProduct.value_ae d q,GlobalSmoothScalarProduct.value_ae d v] with x hq hv
  rw [hq,hv,real_inner_smul_left,real_inner_smul_right]

theorem pivot_lift (q : GlobalSobolevGraph.Value rank) (z : GlobalSobolevGraph.Space rank) :
    HilbertTripleDuality.pivot (GlobalSobolevGraph.value (rank := rank)) (GlobalSmoothScalarProduct.value d q) z=
      HilbertTripleDuality.pivot (GlobalSobolevGraph.value (rank := rank)) q (GlobalSobolevScalarOperator.operator d z) :=
  (GlobalSobolevScalarOperator.inner_value d q z).symm

end
end YangMillsUniqueness.Spatial.ScalarSobolevDuality
