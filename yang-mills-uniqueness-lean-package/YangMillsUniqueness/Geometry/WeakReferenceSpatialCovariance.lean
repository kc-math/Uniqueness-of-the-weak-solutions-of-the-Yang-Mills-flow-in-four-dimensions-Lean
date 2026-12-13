import YangMillsUniqueness.Geometry.WeakReferenceChartDerivative
import YangMillsUniqueness.Geometry.WeakReferenceCovariantComponents
import YangMillsUniqueness.Geometry.ChristoffelHessianCancellation

/-! Spatial tensor covariance of the completed weak reference derivative.
The Hessian cancellation is derived from the actual Riemannian metric. -/

namespace YangMillsUniqueness.Geometry.WeakReferenceSpatialCovariance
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
  [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p q : M) (s : Patch q) (w : C2ChartCoefficients.Window2)
  (hKT : w.K ⊆ (chartAt Domain p).target)
  (himage : w.toWindow.image ⊆ s.U)
  (hS : w.chart.source ⊆ (transition p q).source)
  (hA : EqOn w.chart (transition p q) w.chart.source)

include hS hA in
theorem christoffel_transport (A : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) :
    IntrinsicH1Space.christoffel (BundleChartWeakH1.patch p w hKT) (OpenC2ChartOneForm.valueL w himage A) =
      OpenC2ChartOneForm.lowerPull w himage A +
        OpenC2ChartOneForm.principalPull w himage (IntrinsicH1Space.christoffel s A) := by
  let C := IntrinsicH1Space.christoffel s A
  apply Lp.ext
  filter_upwards [WeakReferenceCovariantComponents.christoffel_ae (BundleChartWeakH1.patch p w hKT)
      (OpenC2ChartOneForm.valueL w himage A), OpenC2ChartOneForm.valueL_ae w himage A,
    (NonlinearChartRestriction.quasiFrom w.toWindow (OpenChartSobolev.image_measure_le w.toWindow himage)).ae
      (WeakReferenceCovariantComponents.christoffel_ae s A),
    CompactChartOperator.pullL_ae w.toWindow (C2ChartCoefficients.principalField w)
      (C2ChartCoefficients.principalField_continuousOn w) (OpenChartSobolev.image_measure_le w.toWindow himage) 2 (by norm_num) C,
    CompactChartOperator.pullL_ae w.toWindow (C2ChartCoefficients.lowerField w)
      (C2ChartCoefficients.lowerField_continuousOn w) (OpenChartSobolev.image_measure_le w.toWindow himage) 2 (by norm_num) A,
    Lp.coeFn_add (OpenC2ChartOneForm.lowerPull w himage A) (OpenC2ChartOneForm.principalPull w himage C),
    ae_restrict_mem w.open_patch.measurableSet] with y ht hv hs hp hl ha hy
  have hct : IntrinsicH1Space.christoffel (BundleChartWeakH1.patch p w hKT)
      (OpenC2ChartOneForm.valueL w himage A) y =
      ChristoffelHessianCancellation.gamma (MetricChristoffelCurvature.christoffel (metric p) y)
        (OpenC2ChartOneForm.valueL w himage A y) :=
    PiLp.ext fun a => PiLp.ext fun i => ht a i
  have hcs : C (NonlinearChartMeasure.point w.chart y) =
      ChristoffelHessianCancellation.gamma
        (MetricChristoffelCurvature.christoffel (metric q) (NonlinearChartMeasure.point w.chart y))
        (A (NonlinearChartMeasure.point w.chart y)) :=
    PiLp.ext fun a => PiLp.ext fun i => hs a i
  change OpenC2ChartOneForm.principalPull w himage C y =
    C2ChartCoefficients.principal (C2ChartCoefficients.jacobian w y) (C (NonlinearChartMeasure.point w.chart y)) at hp
  change OpenC2ChartOneForm.lowerPull w himage A y =
    C2ChartCoefficients.lower (C2ChartCoefficients.hessian w y) (A (NonlinearChartMeasure.point w.chart y)) at hl
  rw [hct, hv, ha]
  change _ = OpenC2ChartOneForm.lowerPull w himage A y + OpenC2ChartOneForm.principalPull w himage C y
  rw [hl, hp, hcs, NonlinearChartMeasure.point_eq _ (w.patch_source hy)]
  exact ChristoffelHessianCancellation.actual_gamma_action p q w hS hA (w.patch_source hy) _

variable [T2Space M] [CompactSpace M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas f]
  (hK : MapsTo (chartAt Domain p).symm w.K f.baseSet)
  (hsK : MapsTo (chartAt Domain q).symm s.K f.baseSet)

include hS hA in
theorem operator_identity :
    (CompactReferenceWeakH1.covariant f p (BundleChartWeakH1.patch p w hKT) hK).comp
      (OpenC2ChartOneForm.map w himage s.open_patch) =
      (OpenC2ChartOneForm.principalPull w himage).comp (CompactReferenceWeakH1.covariant f q s hsK) := by
  apply ContinuousLinearMap.ext
  intro z
  have hR := DFunLike.congr_fun
    (WeakReferenceChartDerivative.operator_identity f p q s w hKT hK hsK himage hS hA) z
  change CompactReferenceWeakH1.targetDerivative f p (BundleChartWeakH1.patch p w hKT) hK
      (OpenC2ChartOneForm.map w himage s.open_patch z) =
    OpenC2ChartOneForm.principalPull w himage (CompactReferenceWeakH1.targetDerivative f q s hsK z) +
      OpenC2ChartOneForm.lowerPull w himage (OneFormH1Space.value s.U z) at hR
  change CompactReferenceWeakH1.covariant f p (BundleChartWeakH1.patch p w hKT) hK
      (OpenC2ChartOneForm.map w himage s.open_patch z) =
    OpenC2ChartOneForm.principalPull w himage (CompactReferenceWeakH1.covariant f q s hsK z)
  rw [WeakReferenceCovariantComponents.covariant_eq_target_sub_christoffel,
    WeakReferenceCovariantComponents.covariant_eq_target_sub_christoffel, hR]
  have hv : OneFormH1Space.value (BundleChartWeakH1.patch p w hKT).U
      (OpenC2ChartOneForm.map w himage s.open_patch z) =
      OpenC2ChartOneForm.valueL w himage (OneFormH1Space.value s.U z) :=
    OpenC2ChartOneForm.value_map w himage s.open_patch z
  rw [hv, christoffel_transport p q s w hKT himage hS hA, map_sub]
  abel

end
end YangMillsUniqueness.Geometry.WeakReferenceSpatialCovariance
