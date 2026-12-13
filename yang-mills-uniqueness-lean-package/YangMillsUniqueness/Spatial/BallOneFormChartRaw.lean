import YangMillsUniqueness.Spatial.OneFormWeakComponents

/-!
# The ball one-form chart theorem in literal array coordinates

The component projections reassemble to the original L2 arrays. This
form of the theorem can be localized without replacing a chosen field.
-/

namespace YangMillsUniqueness.Spatial.BallOneFormChartRaw
noncomputable section
open MeasureTheory Geometry Set Filter Metric
open WeakCoulombAlignment HilbertCurvature C2ChartCoefficients NonlinearChartMeasure
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (w : Window2) {c : Domain} {r : ℝ} (hw : w.toWindow.image ⊆ ball c r)

include hw in
theorem weakGradient_raw (hr : 0 < r)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (TensorFiber rank) 2 (domainMeasure (ball c r)))
    (hD : ∀ a, WeakGradient (ball c r) (fun x => A x a) (fun x => D x a)) (i : Fin 4) :
    WeakGradient w.U
      (fun x => NonlinearChartDifferential.action (fderiv ℝ w.chart x) (A (point w.chart x)) i)
      (fun x => (principal (jacobian w x) (D (point w.chart x)) +
        lower (hessian w x) (A (point w.chart x))) i) := by
  let q := fun a => WeakSobolevClosed.coefficientProjection (ball c r) a A
  let d := fun a => OneFormH1Space.row (ball c r) a D
  have hd (a : Fin 4) : WeakGradient (ball c r) (q a) (d a) :=
    (OneFormWeakComponents.weakGradient_iff _ A D a).mpr (hD a)
  have hq : WeakConnectionSobolev.valueTwo q = A := by
    apply Lp.ext
    filter_upwards [WeakConnectionSobolev.valueTwo_ae q,
      ae_all_iff.mpr (fun a => WeakSobolevClosed.coefficientProjection_ae (ball c r) a A)] with x hx hall
    rw [hx]
    exact PiLp.ext hall
  have hg : gradientTensor d = D := by
    apply Lp.ext
    filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball c r)) 2 d,
      ae_all_iff.mpr (fun a => C2ChartOneForm.row_ae (domainMeasure (ball c r)) a D)] with x hx hall
    change gradientTensor d x = _ at hx
    rw [hx]
    exact PiLp.ext hall
  have he := C2ChartOneForm.weakGradient w hw hr q d hd i
  change WeakGradient w.U
    (WeakSobolevClosed.coefficientProjection w.U i (C2ChartOneForm.valueL w hw 2 (by norm_num) (WeakConnectionSobolev.valueTwo q)))
    (C2ChartOneForm.row w.sourceMeasure i (C2ChartOneForm.gradient w hw (WeakConnectionSobolev.valueTwo q) (gradientTensor d))) at he
  rw [hq, hg] at he
  apply SmoothWeakGradient.weakGradient_congr he
  · filter_upwards [WeakSobolevClosed.coefficientProjection_ae w.U i (C2ChartOneForm.valueL w hw 2 (by norm_num) A),
      C2ChartOneForm.valueL_ae w hw 2 (by norm_num) A] with x h1 h2
    exact h1.trans (congrArg (fun v : CoefficientFiber rank => v i) h2)
  · filter_upwards [C2ChartOneForm.row_ae w.sourceMeasure i (C2ChartOneForm.gradient w hw A D),
      C2ChartOneForm.gradient_ae w hw A D] with x h1 h2
    exact h1.trans (congrArg (fun v : TensorFiber rank => v i) h2)

end
end YangMillsUniqueness.Spatial.BallOneFormChartRaw
