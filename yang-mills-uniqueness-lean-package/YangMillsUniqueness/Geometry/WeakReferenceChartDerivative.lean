import YangMillsUniqueness.Geometry.ReferenceWindowCoefficients
import YangMillsUniqueness.Geometry.ReferenceChartAlgebra
import YangMillsUniqueness.Geometry.BundleChartWeakH1

/-!
# Actual target-reference weak derivative under a C2 spatial chart

The completed weak operator D+B^0 transforms by the actual two-Jacobian
principal map plus the Hessian lower map. This is a proved operator
identity for the constructed reference. The spatial Christoffel term is
not discarded: cancellation of this Hessian with its chart change is
the separate remaining step toward global two-tensor gluing.
-/

namespace YangMillsUniqueness.Geometry.WeakReferenceChartDerivative
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric IntrinsicMetricPatch ManifoldSobolevChart
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance (w : C2ChartCoefficients.Window2) : IsFiniteMeasure (domainMeasure w.U) := w.toWindow.source_finite
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas f]
  (p q : M) (s : Patch q) (w : C2ChartCoefficients.Window2)
  (hKT : w.K ⊆ (chartAt Domain p).target)
  (hK : MapsTo (chartAt Domain p).symm w.K f.baseSet)
  (hsK : MapsTo (chartAt Domain q).symm s.K f.baseSet)
  (himage : w.toWindow.image ⊆ s.U)
  (hS : w.chart.source ⊆ (transition p q).source)
  (hA : EqOn w.chart (transition p q) w.chart.source)

include hS hA in
theorem operator_identity :
    (CompactReferenceWeakH1.targetDerivative f p (BundleChartWeakH1.patch p w hKT) hK).comp
      (OpenC2ChartOneForm.map w himage s.open_patch) =
      (OpenC2ChartOneForm.principalPull w himage).comp (CompactReferenceWeakH1.targetDerivative f q s hsK) +
      (OpenC2ChartOneForm.lowerPull w himage).comp (OneFormH1Space.value s.U) := by
  apply ContinuousLinearMap.ext
  intro z
  let A := OneFormH1Space.value s.U z
  let D := OneFormH1Space.derivative s.U z
  let R := CompactReferenceWeakH1.targetDerivative f q s hsK z
  let z' := OpenC2ChartOneForm.map w himage s.open_patch z
  apply Lp.ext
  filter_upwards [CompactReferenceWeakH1.targetDerivative_ae f p (BundleChartWeakH1.patch p w hKT) hK z',
    OpenC2ChartOneForm.gradient_ae w himage A D, OpenC2ChartOneForm.valueL_ae w himage A,
    (NonlinearChartRestriction.quasiFrom w.toWindow (OpenChartSobolev.image_measure_le w.toWindow himage)).ae
      (CompactReferenceWeakH1.targetDerivative_ae f q s hsK z),
    CompactChartOperator.pullL_ae w.toWindow (C2ChartCoefficients.principalField w)
      (C2ChartCoefficients.principalField_continuousOn w) (OpenChartSobolev.image_measure_le w.toWindow himage) 2 (by norm_num) R,
    CompactChartOperator.pullL_ae w.toWindow (C2ChartCoefficients.lowerField w)
      (C2ChartCoefficients.lowerField_continuousOn w) (OpenChartSobolev.image_measure_le w.toWindow himage) 2 (by norm_num) A,
    Lp.coeFn_add (OpenC2ChartOneForm.principalPull w himage R) (OpenC2ChartOneForm.lowerPull w himage A),
    ae_restrict_mem w.open_patch.measurableSet] with y ht hd ha hs hp hl hsum hy
  have htarget : CompactReferenceWeakH1.targetDerivative f p (BundleChartWeakH1.patch p w hKT) hK z' y =
      OneFormH1Space.derivative w.U z' y + OneFormOperatorActions.lowerL (CompactReferenceWeakH1.coefficients f p y)
        (OneFormH1Space.value w.U z' y) :=
    PiLp.ext fun a => PiLp.ext fun i => ht a i
  have hsource : R (NonlinearChartMeasure.point w.chart y) =
      D (NonlinearChartMeasure.point w.chart y) +
        OneFormOperatorActions.lowerL (CompactReferenceWeakH1.coefficients f q (NonlinearChartMeasure.point w.chart y))
          (A (NonlinearChartMeasure.point w.chart y)) :=
    PiLp.ext fun a => PiLp.ext fun i => hs a i
  change OneFormH1Space.derivative w.U z' y = _ at hd
  change OneFormH1Space.value w.U z' y = _ at ha
  change OpenC2ChartOneForm.principalPull w himage R y =
    C2ChartCoefficients.principal (C2ChartCoefficients.jacobian w y) (R (NonlinearChartMeasure.point w.chart y)) at hp
  change OpenC2ChartOneForm.lowerPull w himage A y =
    C2ChartCoefficients.lower (C2ChartCoefficients.hessian w y) (A (NonlinearChartMeasure.point w.chart y)) at hl
  change CompactReferenceWeakH1.targetDerivative f p (BundleChartWeakH1.patch p w hKT) hK z' y =
    (OpenC2ChartOneForm.principalPull w himage R + OpenC2ChartOneForm.lowerPull w himage A) y
  rw [htarget, hd, ha, hsum]
  change _ = OpenC2ChartOneForm.principalPull w himage R y + OpenC2ChartOneForm.lowerPull w himage A y
  rw [hp, hl, hsource]
  exact ReferenceChartAlgebra.derivative_transport (fderiv ℝ w.chart y)
    (CompactReferenceWeakH1.coefficients f q (NonlinearChartMeasure.point w.chart y)) (CompactReferenceWeakH1.coefficients f p y)
    (fun i => ReferenceWindowCoefficients.change_covector f p q w.toWindow hS hA
      (fun _ hu => hK (w.patch_compact hu)) hy i)
    (C2ChartCoefficients.hessian w y) (A (NonlinearChartMeasure.point w.chart y)) (D (NonlinearChartMeasure.point w.chart y))

end
end YangMillsUniqueness.Geometry.WeakReferenceChartDerivative
