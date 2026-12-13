import YangMillsUniqueness.Spatial.C2TensorPullCoercivity

/-! The actual inverse-coefficient chart push on genuine tensor L2 classes.
It recovers only the ORIGINAL IMAGE. The source scalar may be supplied
by another admitted window on the SAME common integration region. -/
namespace YangMillsUniqueness.Spatial.C2TensorImagePush
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment HilbertCurvature C2ChartCoefficients
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (w : Window2)

def operator : Lp (TensorFiber rank) 2 w.sourceMeasure→L[ℝ]
    Lp (TensorFiber rank) 2 w.toWindow.targetMeasure :=
  (NonlinearChartLp.equivalence w.toWindow 2 (by norm_num)).symm.toContinuousLinearMap.comp
    (C2TensorPullCoercivity.inverseMultiply w)

theorem operator_eq_push (f : Lp (TensorFiber rank) 2 w.sourceMeasure) :
    operator w f=NonlinearChartLp.push w.toWindow 2 (C2TensorPullCoercivity.inverseMultiply w f) := rfl

def bound : ℝ := NonlinearChartLp.pushBound w.toWindow 2*C2TensorPullCoercivity.inverseBound (rank := rank) w

theorem bound_nonneg : 0≤bound (rank := rank) w :=
  mul_nonneg ENNReal.toReal_nonneg (C2TensorPullCoercivity.inverseBound_nonneg w)

theorem norm_operator_le (f : Lp (TensorFiber rank) 2 w.sourceMeasure) :
    ‖operator w f‖≤bound (rank := rank) w*‖f‖ := by
  rw [operator_eq_push]
  have hp := NonlinearChartLp.norm_push_le w.toWindow 2 (by norm_num)
    (C2TensorPullCoercivity.inverseMultiply w f)
  have hi := C2TensorPullCoercivity.norm_inverseMultiply_le w f
  have hc : 0≤NonlinearChartLp.pushBound w.toWindow 2 := ENNReal.toReal_nonneg
  exact hp.trans ((mul_le_mul_of_nonneg_left hi hc).trans_eq (mul_assoc _ _ _).symm)

theorem operator_ae (f : Lp (TensorFiber rank) 2 w.sourceMeasure) :
    operator w f=ᵐ[w.toWindow.targetMeasure] fun x=>
      C2TensorPullCoercivity.inverseField w (NonlinearChartMeasure.point w.chart.symm x)
        (f (NonlinearChartMeasure.point w.chart.symm x)) := by
  filter_upwards [NonlinearChartLp.push_ae w.toWindow 2 (C2TensorPullCoercivity.inverseMultiply w f),
    w.toWindow.quasi_inverse.ae (CompactChartOperator.multiply_ae w.toWindow
      (C2TensorPullCoercivity.inverseField w) (C2TensorPullCoercivity.inverseField_continuousOn w) 2 f)]
    with x hp hi
  exact hp.trans hi

variable (f : Lp (TensorFiber rank) 2 w.sourceMeasure)
  (ψ : Domain→ℝ) (F : Domain→TensorFiber rank)
  (hv : f=ᵐ[w.sourceMeasure] fun x=>ψ x • principalField w x (F (NonlinearChartMeasure.point w.chart x)))

include hv in
theorem inverseMultiply_weighted_ae :
    C2TensorPullCoercivity.inverseMultiply w f=ᵐ[w.sourceMeasure]
      fun x=>ψ x • F (NonlinearChartMeasure.point w.chart x) := by
  filter_upwards [CompactChartOperator.multiply_ae w.toWindow (C2TensorPullCoercivity.inverseField w)
      (C2TensorPullCoercivity.inverseField_continuousOn w) 2 f,
    hv,ae_restrict_mem w.open_patch.measurableSet] with x hi hf hx
  change C2TensorPullCoercivity.inverseMultiply w f x=C2TensorPullCoercivity.inverseField w x (f x) at hi
  rw [hi,hf,map_smul,C2TensorPullCoercivity.inverseField_principal w (w.toWindow.patch_source hx)]

include hv in
/-- The weight needs no extension to the inverse window source. Its
literal source-class formula is transported by the actual quasi-inverse. -/
theorem operator_weighted_ae :
    operator w f=ᵐ[w.toWindow.targetMeasure] fun x=>
      ψ (NonlinearChartMeasure.point w.chart.symm x) • F x := by
  filter_upwards [NonlinearChartLp.push_ae w.toWindow 2 (C2TensorPullCoercivity.inverseMultiply w f),
    w.toWindow.quasi_inverse.ae (inverseMultiply_weighted_ae w f ψ F hv),
    ae_restrict_mem w.toWindow.image_open.measurableSet] with x hp hi hx
  exact hp.trans (hi.trans (congrArg
    (fun y=>ψ (NonlinearChartMeasure.point w.chart.symm x) • F y) (w.toWindow.point_right_inv hx)))

variable {μ : Measure Domain} (hμ : w.toWindow.targetMeasure≤μ)

theorem operator_tensorPull (Q : Lp (TensorFiber rank) 2 μ) :
    operator w (C2TensorPullCoercivity.tensorPull w hμ Q)=NonlinearChartRestriction.restrictL hμ 2 Q :=
  C2TensorPullCoercivity.push_inverse_tensorPull w hμ Q

end
end YangMillsUniqueness.Spatial.C2TensorImagePush
