import YangMillsUniqueness.Geometry.WeakReferenceSpatialCovariance
import YangMillsUniqueness.Geometry.LocalWeakReferenceTensor
import YangMillsUniqueness.Geometry.BundleTwoTensorTransition

/-! The weak reference tensor reconstructs the same actual bundle two-tensor
after a genuine spatial chart and smooth target-frame change. -/

namespace YangMillsUniqueness.Geometry.WeakReferenceTensorChartTransport
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric IntrinsicMetricPatch ManifoldSobolevChart
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance (w : C2ChartCoefficients.Window2) : IsFiniteMeasure (domainMeasure w.U) := w.toWindow.source_finite
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (e f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [MemTrivializationAtlas e] [MemTrivializationAtlas f]
  (p q : M) (s : Patch q) (w : C2ChartCoefficients.Window2)
  (hKT : w.K ⊆ (chartAt Domain p).target)
  (hK : MapsTo (chartAt Domain p).symm w.K (e.baseSet ∩ f.baseSet))
  (hsK : MapsTo (chartAt Domain q).symm s.K e.baseSet)
  (himage : w.toWindow.image ⊆ s.U)
  (hS : w.chart.source ⊆ (transition p q).source)
  (hA : EqOn w.chart (transition p q) w.chart.source)

include hS hA in
theorem covariant_ae (z : OneFormH1Space.Space (rank := rank) s.U) :
    ∀ᵐ y ∂domainMeasure w.U, ∀ a i : Fin 4,
      CompactReferenceWeakH1.covariant f p (BundleChartWeakH1.patch p w hKT) (fun _ hy => (hK hy).2)
        (BundleChartWeakH1.map e f p q s w hKT hK himage z) y a i =
      SmoothBundleFrame.field e f p y
        (C2ChartCoefficients.principal (C2ChartCoefficients.jacobian w y)
          (CompactReferenceWeakH1.covariant e q s hsK z (NonlinearChartMeasure.point w.chart y)) a i) := by
  have he := DFunLike.congr_fun (WeakReferenceSpatialCovariance.operator_identity p q s w hKT himage hS hA e
    (fun _ hy => (hK hy).1) hsK) z
  change CompactReferenceWeakH1.covariant e p (BundleChartWeakH1.patch p w hKT) (fun _ hy => (hK hy).1)
      (OpenC2ChartOneForm.map w himage s.open_patch z) =
    OpenC2ChartOneForm.principalPull w himage (CompactReferenceWeakH1.covariant e q s hsK z) at he
  have hf := WeakReferenceCovariantFrames.covariant_ae e f p (BundleChartWeakH1.patch p w hKT) hK
    (OpenC2ChartOneForm.map w himage s.open_patch z)
  rw [he] at hf
  filter_upwards [hf,
    CompactChartOperator.pullL_ae w.toWindow (C2ChartCoefficients.principalField w)
      (C2ChartCoefficients.principalField_continuousOn w) (OpenChartSobolev.image_measure_le w.toWindow himage) 2
      (by norm_num) (CompactReferenceWeakH1.covariant e q s hsK z)] with y hf hp
  intro a i
  exact (hf a i).trans (congrArg (fun D : TensorFiber rank => SmoothBundleFrame.field e f p y (D a i)) hp)

include hS hA in
theorem coefficients_representative_ae (z : OneFormH1Space.Space (rank := rank) s.U) :
    ∀ᵐ y ∂domainMeasure w.U, ∀ a i : Fin 4,
      CompactReferenceWeakH1.covariant f p (BundleChartWeakH1.patch p w hKT) (fun _ hy => (hK hy).2)
        (BundleChartWeakH1.map e f p q s w hKT hK himage z) y a i =
      BundleTwoTensorCoordinates.coefficients f p (LocalWeakReferenceTensor.representative e s hsK z) y a i := by
  filter_upwards [covariant_ae e f p q s w hKT hK hsK himage hS hA z,
    ae_restrict_mem w.open_patch.measurableSet] with y hc hy
  intro a i
  have hs := w.patch_source hy
  have he : (w.chart : Domain → Domain) =ᶠ[𝓝 y] (transition p q) :=
    Filter.Eventually.mono (w.chart.open_source.mem_nhds hs) fun _ hz => hA hz
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [hc a i, NonlinearChartMeasure.point_eq _ hs]
  have ht := BundleTwoTensorTransition.coefficients_chart e f p q
    (LocalWeakReferenceTensor.representative e s hsK z) (hS hs) (hK (w.patch_compact hy)) a i
  rw [← hA hs, ← hd] at ht
  have hu := himage (mem_image_of_mem w.chart hy)
  simp_rw [LocalWeakReferenceTensor.coefficients_representative e s hsK z hu] at ht
  exact ht.symm

include hS hA in
theorem representative_ae_coordinates (z : OneFormH1Space.Space (rank := rank) s.U) :
    ∀ᵐ y ∂domainMeasure w.U,
      LocalWeakReferenceTensor.representative f (BundleChartWeakH1.patch p w hKT) (fun _ hy => (hK hy).2)
        (BundleChartWeakH1.map e f p q s w hKT hK himage z) ((chartAt Domain p).symm y) =
      LocalWeakReferenceTensor.representative e s hsK z ((chartAt Domain p).symm y) := by
  filter_upwards [coefficients_representative_ae e f p q s w hKT hK hsK himage hS hA z,
    ae_restrict_mem w.open_patch.measurableSet] with y hc hy
  apply BundleTwoTensorCoordinates.coefficients_injective f p _ _
    (hKT (w.patch_compact hy)) (hK (w.patch_compact hy)).2
  intro a i
  rw [LocalWeakReferenceTensor.coefficients_representative f (BundleChartWeakH1.patch p w hKT) _ _ hy a i]
  exact hc a i

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M]

include hS hA in
theorem representative_volume_ae (z : OneFormH1Space.Space (rank := rank) s.U) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (BundleChartWeakH1.patch p w hKT).region,
      LocalWeakReferenceTensor.representative f (BundleChartWeakH1.patch p w hKT) (fun _ hy => (hK hy).2)
        (BundleChartWeakH1.map e f p q s w hKT hK himage z) x =
      LocalWeakReferenceTensor.representative e s hsK z x :=
  (RiemannianPatchAE.ae_iff (BundleChartWeakH1.patch p w hKT)).mpr
    (representative_ae_coordinates e f p q s w hKT hK hsK himage hS hA z)

end
end YangMillsUniqueness.Geometry.WeakReferenceTensorChartTransport
