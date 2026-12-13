import YangMillsUniqueness.Geometry.CollarGaugeSobolev
import YangMillsUniqueness.Gauge.H1OrbitCurvature
import YangMillsUniqueness.Gauge.C2ChartTensorConjugation

/-! Forward collar transport for a physical L2 connection with an actual
H1 weak-gauge image. The same proper gauge and H1 image are transported.
The physical curvature is the constructed two-Jacobian pullback of the
original tensor, not an independently supplied weak-curvature witness.
Only the proved C2 transport interface is used. -/

namespace YangMillsUniqueness.Geometry.CollarH1OrbitTransport
noncomputable section
open MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace HilbertCurvature C2ChartCoefficients
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {B : MetricRadialTransverse.Coefficients}
  (d : SmallMetricBoundaryCollar.Data B) (r : ℝ) (hr : |r|<d.radius)
local notation "w" => CollarSobolevWindow.forward d r hr
local notation "hw" => CollarSobolevWindow.forward_image_subset d r hr
local notation "μ₁" => domainMeasure (ball (0 : Domain) 1)
variable {G : ClosedMatrixGroup rank}

def oneForm : Lp (CoefficientFiber rank) 2 μ₁ →L[ℝ] Lp (CoefficientFiber rank) 2 μ₁ :=
  C2ChartOneForm.valueL w hw 2 (by norm_num)

def curvature : Lp (TensorFiber rank) 2 μ₁ →L[ℝ] Lp (TensorFiber rank) 2 μ₁ :=
  C2ChartOneForm.principalPull w hw

def gauge (R : SobolevGroupGauge.Data G 0 1) : SobolevGroupGauge.Data G 0 1 :=
  let Q := ChartSobolevGauge.pull (w).toWindow hw RescaledNeumannSmallness.unitPositive R
  ⟨Q.value,Q.derivative,Q.weak_gradient⟩

def values (q : Values (rank := rank) (0 : Domain) 1) : Values (rank := rank) (0 : Domain) 1 :=
  C2ChartOneForm.values w hw q

def gradients (q : Values (rank := rank) (0 : Domain) 1)
    (D : Gradients (rank := rank) (0 : Domain) 1) : Gradients (rank := rank) (0 : Domain) 1 :=
  C2ChartOneForm.derivatives w hw q D

theorem oneForm_ae (A : Lp (CoefficientFiber rank) 2 μ₁) :
    oneForm d r hr A =ᵐ[μ₁] fun x =>
      NonlinearChartDifferential.action (fderiv ℝ (w).chart x)
        (A (SmallMetricBoundaryCollar.map B r x)) := by
  have h := C2ChartOneForm.valueL_ae w hw 2 (by norm_num) A
  change oneForm d r hr A =ᵐ[μ₁] _ at h
  simpa only [CollarSobolevWindow.forward_point] using h

theorem curvature_ae (F : Lp (TensorFiber rank) 2 μ₁) :
    curvature d r hr F =ᵐ[μ₁] fun x =>
      principal (jacobian w x) (F (SmallMetricBoundaryCollar.map B r x)) := by
  have h := CompactChartOperator.pullL_ae (w).toWindow (principalField w) (principalField_continuousOn w)
    (NonlinearChartSobolev.image_measure_le (w).toWindow hw) 2 (by norm_num) F
  change curvature d r hr F =ᵐ[μ₁] _ at h
  have hfield (x : Domain) (D : TensorFiber rank) :
      principalField w x D = principal (jacobian w x) D := rfl
  simpa only [CollarSobolevWindow.forward_point,hfield] using h

theorem gauge_value_ae (R : SobolevGroupGauge.Data G 0 1) :
    (gauge d r hr R).value.val =ᵐ[μ₁] fun x => R.value.val (SmallMetricBoundaryCollar.map B r x) := by
  have h := ChartSobolevGauge.pull_value_ae (w).toWindow hw RescaledNeumannSmallness.unitPositive R
  change (gauge d r hr R).value.val =ᵐ[μ₁] _ at h
  simpa only [CollarSobolevWindow.forward_point] using h

theorem gauge_derivative_ae (R : SobolevGroupGauge.Data G 0 1) :
    (gauge d r hr R).derivative =ᵐ[μ₁] fun x =>
      NonlinearChartDifferential.action (fderiv ℝ (w).chart x)
        (R.derivative (SmallMetricBoundaryCollar.map B r x)) := by
  have h := ChartSobolevGauge.pull_derivative_ae (w).toWindow hw RescaledNeumannSmallness.unitPositive R
  change (gauge d r hr R).derivative =ᵐ[μ₁] _ at h
  simpa only [CollarSobolevWindow.forward_point] using h

theorem gauge_gauged (R : SobolevGroupGauge.Data G 0 1) (A : Lp (CoefficientFiber rank) 2 μ₁) :
    (gauge d r hr R).gauged (oneForm d r hr A)=oneForm d r hr (R.gauged A) := by
  letI : IsFiniteMeasure (domainMeasure (w).U) := (w).toWindow.source_finite
  let Q := ChartSobolevGauge.pull (w).toWindow hw RescaledNeumannSmallness.unitPositive R
  have he : (gauge d r hr R).gauged (oneForm d r hr A)=
      Q.gauged (ChartSobolevGauge.oneFormL (w).toWindow hw A) := by
    apply Lp.ext
    filter_upwards [(gauge d r hr R).gauged_ae (oneForm d r hr A),
      Q.gauged_ae (ChartSobolevGauge.oneFormL (w).toWindow hw A)] with x hn hq
    exact PiLp.ext fun i => (hn i).trans (hq i).symm
  exact he.trans (ChartSobolevGauge.pull_gauged (w).toWindow hw RescaledNeumannSmallness.unitPositive R A)

theorem values_two (q : Values (rank := rank) (0 : Domain) 1) :
    WeakConnectionSobolev.valueTwo (values d r hr q)=oneForm d r hr (WeakConnectionSobolev.valueTwo q) := by
  apply Lp.ext
  filter_upwards [WeakConnectionSobolev.valueTwo_ae (values d r hr q),
    ae_all_iff.mpr (fun i => WeakSobolevClosed.coefficientProjection_ae (ball (0 : Domain) 1) i
      (oneForm d r hr (WeakConnectionSobolev.valueTwo q)))] with x hv hp
  exact hv.trans (PiLp.ext hp)

theorem weak_gradients (q : Values (rank := rank) (0 : Domain) 1)
    (D : Gradients (rank := rank) (0 : Domain) 1)
    (hD : ∀ i, WeakGradient (ball (0 : Domain) 1) (q i) (D i)) :
    ∀ i, WeakGradient (ball (0 : Domain) 1) (values d r hr q i) (gradients d r hr q D i) :=
  C2ChartOneForm.weakGradient w hw RescaledNeumannSmallness.unitPositive q D hD

theorem values_mem_lie (q : Values (rank := rank) (0 : Domain) 1)
    (hq : ∀ᵐ x ∂μ₁, ∀ i : Fin 4, q i x∈G.lie) :
    ∀ᵐ x ∂μ₁, ∀ i : Fin 4, values d r hr q i x∈G.lie := by
  have hs : ∀ᵐ x ∂μ₁, ∀ i : Fin 4, WeakConnectionSobolev.valueTwo q x i∈G.lie := by
    filter_upwards [WeakConnectionSobolev.valueTwo_ae q,hq] with x hx hLie
    intro i
    rw [hx]
    exact hLie i
  have ht := ChartSobolevGauge.oneFormL_mem_lie (w).toWindow hw (WeakConnectionSobolev.valueTwo q) hs
  filter_upwards [ht,WeakConnectionSobolev.valueTwo_ae (values d r hr q),
    Lp.ext_iff.mp (values_two d r hr q)] with x hLie hv he
  intro i
  have hi := congrArg (fun a : CoefficientFiber rank => a i) (hv.symm.trans he)
  change values d r hr q i x=oneForm d r hr (WeakConnectionSobolev.valueTwo q) x i at hi
  rw [hi]
  exact hLie i

theorem h1_image (R : SobolevGroupGauge.Data G 0 1)
    (A : Lp (CoefficientFiber rank) 2 μ₁) (q : Values (rank := rank) (0 : Domain) 1)
    (himage : R.gauged A=WeakConnectionSobolev.valueTwo q) :
    (gauge d r hr R).gauged (oneForm d r hr A)=WeakConnectionSobolev.valueTwo (values d r hr q) := by
  rw [gauge_gauged,himage,values_two]

theorem curvature_eq (q : Values (rank := rank) (0 : Domain) 1)
    (D : Gradients (rank := rank) (0 : Domain) 1)
    (hD : ∀ i, WeakGradient (ball (0 : Domain) 1) (q i) (D i)) :
    WeakConnectionSobolev.curvature 0 RescaledNeumannSmallness.unitPositive
      (values d r hr q) (gradients d r hr q D) (weak_gradients d r hr q D hD)=
      curvature d r hr (WeakConnectionSobolev.curvature 0 RescaledNeumannSmallness.unitPositive q D hD) := by
  apply WeakExterior.weakCurvature_unique _ _ _
    (WeakConnectionSobolev.weakCurvature 0 RescaledNeumannSmallness.unitPositive _ _ _)
  rw [values_two]
  exact C2ChartWeakCurvature.weakCurvature w hw RescaledNeumannSmallness.unitPositive q D hD

theorem curvature_conjugate (R : SobolevGroupGauge.Data G 0 1) (F : Lp (TensorFiber rank) 2 μ₁) :
    curvature d r hr (TensorCurvatureTransfer.conjugate R.value.val F R.orthogonal)=
      TensorCurvatureTransfer.conjugate (gauge d r hr R).value.val
        (curvature d r hr F) (gauge d r hr R).orthogonal :=
  C2ChartTensorConjugation.pull_conjugate w hw RescaledNeumannSmallness.unitPositive R F

/-- Genuine weak curvature covariance for the transported rough source,
deduced from its retained H1 image. No physical H1 derivative is used. -/
theorem weak_curvature (R : SobolevGroupGauge.Data G 0 1)
    (A : Lp (CoefficientFiber rank) 2 μ₁) (F : Lp (TensorFiber rank) 2 μ₁)
    (hF : WeakExterior.WeakCurvature (ball (0 : Domain) 1) A F)
    (q : Values (rank := rank) (0 : Domain) 1) (D : Gradients (rank := rank) (0 : Domain) 1)
    (hD : ∀ i, WeakGradient (ball (0 : Domain) 1) (q i) (D i))
    (himage : R.gauged A=WeakConnectionSobolev.valueTwo q) :
    WeakExterior.WeakCurvature (ball (0 : Domain) 1) (oneForm d r hr A) (curvature d r hr F) := by
  apply H1OrbitCurvature.weakCurvature_of_h1_image RescaledNeumannSmallness.unitPositive
    (gauge d r hr R) _ _ (values d r hr q) (gradients d r hr q D)
    (weak_gradients d r hr q D hD) (h1_image d r hr R A q himage)
  rw [curvature_eq,← curvature_conjugate,
    H1OrbitCurvature.curvature_of_h1_image RescaledNeumannSmallness.unitPositive R A F hF q D hD himage]

theorem norm_curvature_le (F : Lp (TensorFiber rank) 2 μ₁) :
    ‖curvature d r hr F‖≤
      (CompactChartOperator.bound (w).toWindow (principalField (rank := rank) w)*
        NonlinearChartLp.pullBound (w).toWindow 2)*‖F‖ :=
  CompactChartOperator.norm_pullL_le (w).toWindow (principalField w) (principalField_continuousOn w)
    (NonlinearChartSobolev.image_measure_le (w).toWindow hw) 2 (by norm_num) F

end
end YangMillsUniqueness.Geometry.CollarH1OrbitTransport
