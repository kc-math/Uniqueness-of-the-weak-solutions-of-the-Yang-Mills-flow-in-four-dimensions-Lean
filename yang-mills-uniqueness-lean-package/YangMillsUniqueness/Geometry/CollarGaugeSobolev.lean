import YangMillsUniqueness.Geometry.CollarOneFormSobolev
import YangMillsUniqueness.Gauge.MetricGaugeNode

/-! The same proper-group gauge is composed with the actual inverse
collar. Its first derivative uses the inverse Jacobian. Its second weak
derivative contains both inverse-Jacobian factors and the genuine
derivative-of-Jacobian lower term. The final node theorem derives all
source regularity witnesses from the actual H1 gauge action. -/

namespace YangMillsUniqueness.Geometry.CollarGaugeSobolev
noncomputable section
open MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace HilbertCurvature
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : IsFiniteMeasure (domainMeasure (ball (0 : Domain) 1)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {B : MetricRadialTransverse.Coefficients}
  (d : SmallMetricBoundaryCollar.Data B) (r : ℝ) (hr : |r|<d.radius)
local notation "w" => CollarSobolevWindow.backward d r hr
local notation "hw" => CollarSobolevWindow.backward_image_subset d r hr
local notation "μₓ" => domainMeasure (ball (0 : Domain) 1)
variable {G : ClosedMatrixGroup rank}

def gauge (W : SobolevGroupGauge.Data G 0 1) : SobolevGroupGauge.Data G 0 1 :=
  let Q := ChartSobolevGauge.pull (w).toWindow hw RescaledNeumannSmallness.unitPositive W
  ⟨Q.value,Q.derivative,Q.weak_gradient⟩

theorem value_ae (W : SobolevGroupGauge.Data G 0 1) :
    (gauge d r hr W).value.val =ᵐ[μₓ] fun x =>
      W.value.val ((SmallMetricBoundaryCollar.homeomorph d r hr).symm x) := by
  have h := ChartSobolevGauge.pull_value_ae (w).toWindow hw RescaledNeumannSmallness.unitPositive W
  change (gauge d r hr W).value.val =ᵐ[μₓ] _ at h
  simpa only [CollarSobolevWindow.backward_point] using h

theorem derivative_ae (W : SobolevGroupGauge.Data G 0 1) :
    (gauge d r hr W).derivative =ᵐ[μₓ] fun x =>
      NonlinearChartDifferential.action (fderiv ℝ (w).chart x)
        (W.derivative ((SmallMetricBoundaryCollar.homeomorph d r hr).symm x)) := by
  have h := ChartSobolevGauge.pull_derivative_ae (w).toWindow hw RescaledNeumannSmallness.unitPositive W
  change (gauge d r hr W).derivative =ᵐ[μₓ] _ at h
  simpa only [CollarSobolevWindow.backward_point] using h

theorem norm_value_le (W : SobolevGroupGauge.Data G 0 1) :
    ‖(gauge d r hr W).value.val‖≤NonlinearChartLp.pullBound (w).toWindow 2*‖W.value.val‖ :=
  NonlinearChartSobolev.norm_valueL_le (w).toWindow hw W.value.val

theorem norm_derivative_le (W : SobolevGroupGauge.Data G 0 1) :
    ‖(gauge d r hr W).derivative‖≤
      CollarOneFormSobolev.valueBound (rank := rank) d r hr 2 (by norm_num)*‖W.derivative‖ :=
  (C2ChartOneForm.valueL w hw 2 (by norm_num)).le_opNorm W.derivative

theorem gauged (W : SobolevGroupGauge.Data G 0 1) (A : Lp (CoefficientFiber rank) 2 μₓ) :
    (gauge d r hr W).gauged (C2ChartOneForm.valueL w hw 2 (by norm_num) A)=
      C2ChartOneForm.valueL w hw 2 (by norm_num) (W.gauged A) := by
  letI : IsFiniteMeasure (domainMeasure (w).U) := (w).toWindow.source_finite
  let Q := ChartSobolevGauge.pull (w).toWindow hw RescaledNeumannSmallness.unitPositive W
  have he : (gauge d r hr W).gauged (C2ChartOneForm.valueL w hw 2 (by norm_num) A)=
      Q.gauged (ChartSobolevGauge.oneFormL (w).toWindow hw A) := by
    apply Lp.ext
    filter_upwards [(gauge d r hr W).gauged_ae (C2ChartOneForm.valueL w hw 2 (by norm_num) A),
      Q.gauged_ae (ChartSobolevGauge.oneFormL (w).toWindow hw A)] with x hn hq
    exact PiLp.ext fun i => (hn i).trans (hq i).symm
  exact he.trans (ChartSobolevGauge.pull_gauged (w).toWindow hw RescaledNeumannSmallness.unitPositive W A)

def derivativeValues (W : SobolevGroupGauge.Data G 0 1) : Values (rank := rank) (0 : Domain) 1 :=
  fun i => WeakSobolevClosed.coefficientProjection (ball (0 : Domain) 1) i W.derivative

theorem derivativeValues_two (W : SobolevGroupGauge.Data G 0 1) :
    WeakConnectionSobolev.valueTwo (derivativeValues W)=W.derivative := by
  apply Lp.ext
  filter_upwards [WeakConnectionSobolev.valueTwo_ae (derivativeValues W),
    ae_all_iff.mpr (fun i => WeakSobolevClosed.coefficientProjection_ae (ball (0 : Domain) 1) i W.derivative)]
    with x hv hp
  exact hv.trans (PiLp.ext hp)

def secondGradients (W : SobolevGroupGauge.Data G 0 1)
    (H : Gradients (rank := rank) (0 : Domain) 1) : Gradients (rank := rank) (0 : Domain) 1 :=
  CollarOneFormSobolev.gradients d r hr (derivativeValues W) H

theorem second_weak (W : SobolevGroupGauge.Data G 0 1)
    (H : Gradients (rank := rank) (0 : Domain) 1)
    (hH : ∀ i, WeakGradient (ball (0 : Domain) 1) (fun x => W.derivative x i) (H i)) :
    ∀ i, WeakGradient (ball (0 : Domain) 1)
      (fun x => (gauge d r hr W).derivative x i) (secondGradients d r hr W H i) := by
  have hsource (i : Fin 4) : WeakGradient (ball (0 : Domain) 1) (derivativeValues W i) (H i) :=
    SmoothWeakGradient.weakGradient_congr (hH i)
      (WeakSobolevClosed.coefficientProjection_ae (ball (0 : Domain) 1) i W.derivative).symm
      (EventuallyEq.refl _ _)
  intro i
  have hv : CollarOneFormSobolev.values d r hr (derivativeValues W) i=
      WeakSobolevClosed.coefficientProjection (ball (0 : Domain) 1) i (gauge d r hr W).derivative := by
    change WeakSobolevClosed.coefficientProjection (ball (0 : Domain) 1) i
      (C2ChartOneForm.valueL w hw 2 (by norm_num) (WeakConnectionSobolev.valueTwo (derivativeValues W)))=_
    rw [derivativeValues_two]
    rfl
  have h := CollarOneFormSobolev.weak_gradients d r hr (derivativeValues W) H hsource i
  rw [hv] at h
  exact SmoothWeakGradient.weakGradient_congr h
    (WeakSobolevClosed.coefficientProjection_ae (ball (0 : Domain) 1) i (gauge d r hr W).derivative)
    (EventuallyEq.refl _ _)

theorem norm_second_le (W : SobolevGroupGauge.Data G 0 1)
    (H : Gradients (rank := rank) (0 : Domain) 1) :
    ‖gradientTensor (secondGradients d r hr W H)‖≤
      CollarOneFormSobolev.principalBound (rank := rank) d r hr*‖gradientTensor H‖+
        CollarOneFormSobolev.lowerBound (rank := rank) d r hr*‖W.derivative‖ := by
  have h := CollarOneFormSobolev.norm_tensor_le d r hr (derivativeValues W) H
  rwa [derivativeValues_two] at h

theorem four_ae (W : SobolevGroupGauge.Data G 0 1)
    (E : Lp (CoefficientFiber rank) 4 μₓ) (hE : E =ᵐ[μₓ] W.derivative) :
    CollarOneFormSobolev.four d r hr E =ᵐ[μₓ] (gauge d r hr W).derivative := by
  filter_upwards [C2ChartOneForm.valueL_ae w hw 4 (by norm_num) E,
    NonlinearChartSobolev.gradientL_ae (w).toWindow hw W.derivative,
    (NonlinearChartRestriction.quasiFrom (w).toWindow
      (NonlinearChartSobolev.image_measure_le (w).toWindow hw)).ae hE] with x h4 h2 he
  exact h4.trans ((congrArg (NonlinearChartDifferential.action (fderiv ℝ (w).chart x)) he).trans h2.symm)

/-- For an actual metric node the second-order input is derived from its
genuine physical/target H1 data and its actual gauge action. -/
theorem node_second_order {C : Fin 4 → Fin 4 → Domain → ℝ} (N : MetricGaugeNode.Data G 1 C) :
    ∃ (E : Lp (CoefficientFiber rank) 4 μₓ) (H : Gradients (rank := rank) (0 : Domain) 1),
      E =ᵐ[μₓ] (gauge d r hr N.gauge).derivative ∧
      (∀ i, WeakGradient (ball (0 : Domain) 1) (fun x => (gauge d r hr N.gauge).derivative x i) (H i)) ∧
      ‖E‖≤CollarOneFormSobolev.valueBound (rank := rank) d r hr 4 (by norm_num)*
        (‖N.target.four‖+‖N.physicalFour RescaledNeumannSmallness.unitPositive‖) ∧
      ‖gradientTensor H‖≤CollarOneFormSobolev.principalBound (rank := rank) d r hr*
        (2*(‖N.target.tensor‖+‖gradientTensor N.physicalGradient‖)+
          4*(‖N.target.four‖+‖N.physicalFour RescaledNeumannSmallness.unitPositive‖)^2)+
        CollarOneFormSobolev.lowerBound (rank := rank) d r hr*‖N.gauge.derivative‖ := by
  obtain ⟨E,H,hE,hEb,hH,_hformula,hHb⟩ := N.exists_secondWeakGradient RescaledNeumannSmallness.unitPositive
  refine ⟨CollarOneFormSobolev.four d r hr E,secondGradients d r hr N.gauge H,
    four_ae d r hr N.gauge E hE,second_weak d r hr N.gauge H hH,?_,?_⟩
  · exact (CollarOneFormSobolev.norm_four_le d r hr E).trans
      (mul_le_mul_of_nonneg_left hEb (CollarOneFormSobolev.valueBound_nonneg d r hr 4 (by norm_num)))
  · exact (norm_second_le d r hr N.gauge H).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hHb
        (CollarOneFormSobolev.principalBound_nonneg d r hr)) _)

end
end YangMillsUniqueness.Geometry.CollarGaugeSobolev
