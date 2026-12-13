import YangMillsUniqueness.Gauge.ChartSobolevGauge
import YangMillsUniqueness.Spatial.C2ChartOneForm

/-! The actual two-covector chart pullback commutes with conjugation by
the same pulled proper-group gauge. The equality is between constructed
L2 classes, with both Jacobian factors and null-set transport retained. -/

namespace YangMillsUniqueness.Gauge.C2ChartTensorConjugation
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment HilbertCurvature C2ChartCoefficients
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem principal_action (J : Jacobian) (S : MatrixFiber rank) (F : TensorFiber rank) :
    principal J (TensorCurvatureTransfer.action S F)=
      TensorCurvatureTransfer.action S (principal J F) := by
  ext i j
  simp only [principal_apply,TensorCurvatureTransfer.action_apply,
    Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]

variable (w : Window2) {G : ClosedMatrixGroup rank} {c : Domain} {r : ℝ}
  (hw : w.toWindow.image⊆ball c r)

theorem pull_conjugate (hr : 0<r) (R : SobolevGroupGauge.Data G c r)
    (F : Lp (TensorFiber rank) 2 (domainMeasure (ball c r))) :
    C2ChartOneForm.principalPull w hw (TensorCurvatureTransfer.conjugate R.value.val F R.orthogonal)=
      TensorCurvatureTransfer.conjugate (ChartSobolevGauge.pull w.toWindow hw hr R).value.val
        (C2ChartOneForm.principalPull w hw F)
        (ChartSobolevGauge.pull w.toWindow hw hr R).orthogonalValue.property := by
  apply Lp.ext
  filter_upwards [CompactChartOperator.pullL_ae w.toWindow (principalField w)
      (principalField_continuousOn w) (NonlinearChartSobolev.image_measure_le w.toWindow hw)
      2 (by norm_num) (TensorCurvatureTransfer.conjugate R.value.val F R.orthogonal),
    CompactChartOperator.pullL_ae w.toWindow (principalField w) (principalField_continuousOn w)
      (NonlinearChartSobolev.image_measure_le w.toWindow hw) 2 (by norm_num) F,
    TensorCurvatureTransfer.conjugate_ae (ChartSobolevGauge.pull w.toWindow hw hr R).value.val
      (C2ChartOneForm.principalPull w hw F)
      (ChartSobolevGauge.pull w.toWindow hw hr R).orthogonalValue.property,
    ChartSobolevGauge.pull_value_ae w.toWindow hw hr R,
    (NonlinearChartRestriction.quasiFrom w.toWindow
      (NonlinearChartSobolev.image_measure_le w.toWindow hw)).ae
      (TensorCurvatureTransfer.conjugate_ae R.value.val F R.orthogonal)] with x hp hF hc hR hs
  change C2ChartOneForm.principalPull w hw (TensorCurvatureTransfer.conjugate R.value.val F R.orthogonal) x=
    principal (jacobian w x) _ at hp
  change C2ChartOneForm.principalPull w hw F x=principal (jacobian w x) _ at hF
  rw [hp,hc,hR,hF,hs,principal_action]

end
end YangMillsUniqueness.Gauge.C2ChartTensorConjugation
