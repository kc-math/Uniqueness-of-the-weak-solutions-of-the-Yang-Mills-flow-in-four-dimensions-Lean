import YangMillsUniqueness.Spatial.ChartLpInfinity
import YangMillsUniqueness.Spatial.C2ChartCovariantPolynomial

/-! Genuine L2 covariance of d_A psi for an L2 connection and bounded
test. The test has an actual L2 derivative tensor. No derivative of A
and no smoothness of the physical connection is required. -/

namespace YangMillsUniqueness.Spatial.C2ChartCovariantTensor
noncomputable section
open MeasureTheory Geometry Set Filter Metric
open WeakCoulombAlignment WeakNormalBallTrace HilbertCurvature C2ChartCoefficients
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
variable {rank : ℕ} (w : Window2) {c : Domain} {r : ℝ}
  (hw : w.toWindow.image⊆ball c r)
local notation "μ" => domainMeasure (ball c r)

def bounded : Lp (CoefficientFiber rank) ∞ μ →L[ℝ] Lp (CoefficientFiber rank) ∞ w.sourceMeasure :=
  ChartLpInfinity.covectorL w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw)

theorem bounded_ae (ψ : Lp (CoefficientFiber rank) ∞ μ) :
    bounded w hw ψ =ᵐ[w.sourceMeasure] fun y =>
      NonlinearChartDifferential.action (fderiv ℝ w.chart y) (ψ (NonlinearChartMeasure.point w.chart y)) :=
  ChartLpInfinity.covector_ae w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw) ψ

theorem norm_bounded_le (ψ : Lp (CoefficientFiber rank) ∞ μ) :
    ‖bounded w hw ψ‖≤NonlinearChartDifferential.bound rank w.toWindow*‖ψ‖ :=
  ChartLpInfinity.norm_covector_le w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw) ψ

theorem bounded_compatible (q : Lp (CoefficientFiber rank) 2 μ) (ψ : Lp (CoefficientFiber rank) ∞ μ)
    (hq : q =ᵐ[μ] ψ) :
    C2ChartOneForm.valueL w hw 2 (by norm_num) q =ᵐ[w.sourceMeasure] bounded w hw ψ :=
  ChartLpInfinity.covector_compatible w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw)
    (by norm_num) q ψ hq

theorem source_tensor_ae (D : Lp (TensorFiber rank) 2 μ) (A : Lp (CoefficientFiber rank) 2 μ)
    (ψ : Lp (CoefficientFiber rank) ∞ μ) :
    BoundedTestCovariantTensor.full μ D A ψ =ᵐ[μ] fun x =>
      C2ChartCovariantPolynomial.tensor (D x) (A x) (ψ x) := by
  filter_upwards [BoundedTestCovariantTensor.full_ae μ D A ψ] with x hx
  ext i j
  exact hx i j

theorem covariance (D : Lp (TensorFiber rank) 2 μ) (A q : Lp (CoefficientFiber rank) 2 μ)
    (ψ : Lp (CoefficientFiber rank) ∞ μ) (hq : q =ᵐ[μ] ψ) :
    BoundedTestCovariantTensor.full w.sourceMeasure (C2ChartOneForm.gradient w hw q D)
      (C2ChartOneForm.valueL w hw 2 (by norm_num) A) (bounded w hw ψ)=
    C2ChartOneForm.principalPull w hw (BoundedTestCovariantTensor.full μ D A ψ) := by
  apply Lp.ext
  filter_upwards [BoundedTestCovariantTensor.full_ae w.sourceMeasure (C2ChartOneForm.gradient w hw q D)
      (C2ChartOneForm.valueL w hw 2 (by norm_num) A) (bounded w hw ψ),
    C2ChartOneForm.gradient_ae w hw q D,C2ChartOneForm.valueL_ae w hw 2 (by norm_num) A,
    bounded_ae w hw ψ,
    CompactChartOperator.pullL_ae w.toWindow (principalField w) (principalField_continuousOn w)
      (NonlinearChartSobolev.image_measure_le w.toWindow hw) 2 (by norm_num)
      (BoundedTestCovariantTensor.full μ D A ψ),
    (NonlinearChartRestriction.quasiFrom w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw)).ae
      (source_tensor_ae D A ψ),
    (NonlinearChartRestriction.quasiFrom w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw)).ae hq,
    ae_restrict_mem w.open_patch.measurableSet] with y ht hD hA hψ hP hs he hy
  have htarget : BoundedTestCovariantTensor.full w.sourceMeasure (C2ChartOneForm.gradient w hw q D)
      (C2ChartOneForm.valueL w hw 2 (by norm_num) A) (bounded w hw ψ) y=
      C2ChartCovariantPolynomial.tensor (C2ChartOneForm.gradient w hw q D y)
        (C2ChartOneForm.valueL w hw 2 (by norm_num) A y) (bounded w hw ψ y) := by
    ext i j
    exact ht i j
  change C2ChartOneForm.principalPull w hw (BoundedTestCovariantTensor.full μ D A ψ) y=_ at hP
  rw [htarget,hD,hA,hψ,hP,hs,he]
  change C2ChartCovariantPolynomial.tensor
      (principal (jacobian w y) (D (NonlinearChartMeasure.point w.chart y))+
        lower (hessian w y) (ψ (NonlinearChartMeasure.point w.chart y)))
      (C2ChartWeakCurvature.formAction (jacobian w y) (A (NonlinearChartMeasure.point w.chart y)))
      (C2ChartWeakCurvature.formAction (jacobian w y) (ψ (NonlinearChartMeasure.point w.chart y)))=_
  exact C2ChartCovariantPolynomial.covariance (jacobian w y) (hessian w y)
    (fun i j a => C2ChartCalculus.hessian_symm w (w.patch_source hy) i j a) _ _ _

theorem weak_gradient (hr : 0<r) (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hwq : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (ψ : Lp (CoefficientFiber rank) ∞ μ) (hq : WeakConnectionSobolev.valueTwo q =ᵐ[μ] ψ) (i : Fin 4) :
    WeakGradient w.U (fun y => bounded w hw ψ y i) (C2ChartOneForm.derivatives w hw q D i) := by
  apply SmoothWeakGradient.weakGradient_congr (C2ChartOneForm.weakGradient w hw hr q D hwq i)
    _ (EventuallyEq.refl _ _)
  filter_upwards [WeakSobolevClosed.coefficientProjection_ae w.U i
    (C2ChartOneForm.valueL w hw 2 (by norm_num) (WeakConnectionSobolev.valueTwo q)),
    bounded_compatible w hw (WeakConnectionSobolev.valueTwo q) ψ hq] with y hp he
  exact hp.trans (congrArg (fun z : CoefficientFiber rank => z i) he)

end
end YangMillsUniqueness.Spatial.C2ChartCovariantTensor
