import YangMillsUniqueness.Spatial.C2ChartCalculus
import YangMillsUniqueness.Spatial.WeakConnectionSobolev

/-!
# Actual H1 connection one-forms under C2 charts

Both derivative terms are constructed in L2 by the actual compact
operator bounds. Strong smooth graph approximation proves each target
component's weak derivative. The same pullback has its actual critical
L4 representative. The source need not satisfy a Coulomb condition.
-/

namespace YangMillsUniqueness.Spatial.C2ChartOneForm
noncomputable section
open MeasureTheory Geometry Set Filter Metric
open WeakCoulombAlignment WeakNormalBallTrace HilbertCurvature C2ChartCoefficients
open scoped ENNReal Topology BigOperators ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (w : Window2) {c : Domain} {r : ℝ} (hw : w.toWindow.image ⊆ ball c r)

def valueL (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ (⊤ : ℝ≥0∞)) :
    Lp (CoefficientFiber rank) p (domainMeasure (ball c r)) →L[ℝ] Lp (CoefficientFiber rank) p w.sourceMeasure :=
  NonlinearChartDifferential.pullL w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw) p hp

def principalPull : Lp (TensorFiber rank) 2 (domainMeasure (ball c r)) →L[ℝ] Lp (TensorFiber rank) 2 w.sourceMeasure :=
  CompactChartOperator.pullL w.toWindow (principalField w) (principalField_continuousOn w)
    (NonlinearChartSobolev.image_measure_le w.toWindow hw) 2 (by norm_num)
def lowerPull : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) →L[ℝ] Lp (TensorFiber rank) 2 w.sourceMeasure :=
  CompactChartOperator.pullL w.toWindow (lowerField w) (lowerField_continuousOn w)
    (NonlinearChartSobolev.image_measure_le w.toWindow hw) 2 (by norm_num)

def gradient (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (TensorFiber rank) 2 (domainMeasure (ball c r))) : Lp (TensorFiber rank) 2 w.sourceMeasure :=
  principalPull w hw D + lowerPull w hw A

theorem valueL_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ (⊤ : ℝ≥0∞))
    (A : Lp (CoefficientFiber rank) p (domainMeasure (ball c r))) :
    valueL w hw p hp A =ᵐ[w.sourceMeasure]
      fun x => NonlinearChartDifferential.action (fderiv ℝ w.chart x) (A (NonlinearChartMeasure.point w.chart x)) :=
  NonlinearChartDifferential.pullL_ae w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw) p hp A

theorem gradient_ae (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (TensorFiber rank) 2 (domainMeasure (ball c r))) :
    gradient w hw A D =ᵐ[w.sourceMeasure] fun x =>
      principal (jacobian w x) (D (NonlinearChartMeasure.point w.chart x)) +
        lower (hessian w x) (A (NonlinearChartMeasure.point w.chart x)) := by
  filter_upwards [Lp.coeFn_add (principalPull w hw D) (lowerPull w hw A),
    CompactChartOperator.pullL_ae w.toWindow (principalField w) (principalField_continuousOn w)
      (NonlinearChartSobolev.image_measure_le w.toWindow hw) 2 (by norm_num) D,
    CompactChartOperator.pullL_ae w.toWindow (lowerField w) (lowerField_continuousOn w)
      (NonlinearChartSobolev.image_measure_le w.toWindow hw) 2 (by norm_num) A] with x hg hp hl
  change gradient w hw A D x = _ at hg
  change principalPull w hw D x = _ at hp
  change lowerPull w hw A x = _ at hl
  rw [hg]
  change principalPull w hw D x + lowerPull w hw A x = _
  rw [hp, hl]
  rfl

theorem norm_gradient_le (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (TensorFiber rank) 2 (domainMeasure (ball c r))) :
    ‖gradient w hw A D‖ ≤
      (CompactChartOperator.bound w.toWindow (principalField (rank := rank) w) * NonlinearChartLp.pullBound w.toWindow 2) * ‖D‖ +
      (CompactChartOperator.bound w.toWindow (lowerField (rank := rank) w) * NonlinearChartLp.pullBound w.toWindow 2) * ‖A‖ :=
  (norm_add_le _ _).trans (add_le_add
    (CompactChartOperator.norm_pullL_le w.toWindow (principalField w) (principalField_continuousOn w)
      (NonlinearChartSobolev.image_measure_le w.toWindow hw) 2 (by norm_num) D)
    (CompactChartOperator.norm_pullL_le w.toWindow (lowerField w) (lowerField_continuousOn w)
      (NonlinearChartSobolev.image_measure_le w.toWindow hw) 2 (by norm_num) A))

def row (μ : Measure Domain) (i : Fin 4) : Lp (TensorFiber rank) 2 μ →L[ℝ] Lp (CoefficientFiber rank) 2 μ :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i).compLpL 2 μ

theorem row_ae (μ : Measure Domain) (i : Fin 4) (D : Lp (TensorFiber rank) 2 μ) :
    row μ i D =ᵐ[μ] fun x => D x i :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i).coeFn_compLpL D

theorem weakGradient_smooth (f : MatrixConnection rank) (hf : ∀ a, ContDiff ℝ 1 (fun x => f x a))
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (TensorFiber rank) 2 (domainMeasure (ball c r)))
    (hA : A =ᵐ[domainMeasure (ball c r)] C2ChartCalculus.sourceValue f)
    (hD : D =ᵐ[domainMeasure (ball c r)] C2ChartCalculus.sourceGradient f) (i : Fin 4) :
    WeakGradient w.U (WeakSobolevClosed.coefficientProjection w.U i (valueL w hw 2 (by norm_num) A))
      (row w.sourceMeasure i (gradient w hw A D)) := by
  have hc := (C2ChartCalculus.oneForm_c1 w f hf i).mono w.patch_source
  apply SmoothWeakGradient.weakGradient_congr
    (LocalSmoothWeakGradient.weakGradient_coordinateGradient_on w.open_patch hc)
  · filter_upwards [WeakSobolevClosed.coefficientProjection_ae w.U i (valueL w hw 2 (by norm_num) A),
      valueL_ae w hw 2 (by norm_num) A,
      (NonlinearChartRestriction.quasiFrom w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw)).ae hA,
      ae_restrict_mem w.open_patch.measurableSet] with x hp ha hfa hx
    rw [hp, ha, hfa, NonlinearChartMeasure.point_eq _ (w.patch_source hx)]
    rfl
  · filter_upwards [row_ae w.sourceMeasure i (gradient w hw A D), gradient_ae w hw A D,
      (NonlinearChartRestriction.quasiFrom w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw)).ae hA,
      (NonlinearChartRestriction.quasiFrom w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw)).ae hD,
      ae_restrict_mem w.open_patch.measurableSet] with x hp hd hfa hfd hx
    rw [hp, hd, hfa, hfd, NonlinearChartMeasure.point_eq _ (w.patch_source hx)]
    ext j
    exact C2ChartCalculus.derivative_oneForm w f hf hx i j

def values (q : Values (rank := rank) c r) (i : Fin 4) : Lp (MatrixFiber rank) 2 w.sourceMeasure :=
  WeakSobolevClosed.coefficientProjection w.U i (valueL w hw 2 (by norm_num) (WeakConnectionSobolev.valueTwo q))
def derivatives (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r) (i : Fin 4) :
    Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  row w.sourceMeasure i (gradient w hw (WeakConnectionSobolev.valueTwo q) (gradientTensor D))

/-- Every actual H1 source one-form has the constructed L2 weak
derivatives, including both chart derivative terms. -/
theorem weakGradient (hr : 0 < r) (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hD : ∀ a, WeakGradient (ball c r) (q a) (D a)) (i : Fin 4) :
    WeakGradient w.U (values w hw q i) (derivatives w hw q D i) := by
  letI : IsFiniteMeasure (domainMeasure w.U) := w.toWindow.source_finite
  obtain ⟨B⟩ := WeakConnectionSobolev.nonempty_smoothApproximation c hr q D hD
  have hg (n : ℕ) : gradientTensor (B.gradient n) =ᵐ[domainMeasure (ball c r)]
      C2ChartCalculus.sourceGradient (B.field n) := by
    filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball c r)) 2 (B.gradient n),
      ae_all_iff.mpr (B.gradient_ae n)] with x hx hall
    change gradientTensor (B.gradient n) x = _ at hx
    rw [hx]
    exact PiLp.ext hall
  have hgt : Tendsto (fun n => gradientTensor (B.gradient n)) atTop (𝓝 (gradientTensor D)) :=
    HilbertArrayLp.tendsto_assemble _ 2 B.gradient_tendsto
  apply WeakSobolevClosed.weakGradient_of_L2_tendsto w.U
    (fun n => WeakSobolevClosed.coefficientProjection w.U i (valueL w hw 2 (by norm_num) (B.two n)))
    (fun n => row w.sourceMeasure i (gradient w hw (B.two n) (gradientTensor (B.gradient n))))
  · intro n
    exact weakGradient_smooth w hw (B.field n) (fun a => (B.smooth n a).of_le (by simp))
      (B.two n) _ (B.two_ae n) (hg n) i
  · exact ((WeakSobolevClosed.coefficientProjection w.U i).continuous.tendsto _).comp
      (((valueL w hw 2 (by norm_num)).continuous.tendsto _).comp B.two_tendsto)
  · exact ((row w.sourceMeasure i).continuous.tendsto _).comp
      ((((principalPull w hw).continuous.tendsto _).comp hgt).add
        (((lowerPull w hw).continuous.tendsto _).comp B.two_tendsto))

def critical (hr : 0 < r) (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hD : ∀ a, WeakGradient (ball c r) (q a) (D a)) : Lp (CoefficientFiber rank) 4 w.sourceMeasure :=
  valueL w hw 4 (by norm_num) (WeakConnectionSobolev.valueFour c hr q D hD)

theorem critical_compatible (hr : 0 < r) (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hD : ∀ a, WeakGradient (ball c r) (q a) (D a)) :
    critical w hw hr q D hD =ᵐ[w.sourceMeasure] valueL w hw 2 (by norm_num) (WeakConnectionSobolev.valueTwo q) := by
  filter_upwards [valueL_ae w hw 4 (by norm_num) (WeakConnectionSobolev.valueFour c hr q D hD),
    valueL_ae w hw 2 (by norm_num) (WeakConnectionSobolev.valueTwo q),
    (NonlinearChartRestriction.quasiFrom w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw)).ae
      ((WeakConnectionSobolev.valueFour_ae c hr q D hD).trans (WeakConnectionSobolev.valueTwo_ae q).symm)]
    with x h4 h2 he
  change critical w hw hr q D hD x = _ at h4
  rw [h4, h2, he]

end
end YangMillsUniqueness.Spatial.C2ChartOneForm
