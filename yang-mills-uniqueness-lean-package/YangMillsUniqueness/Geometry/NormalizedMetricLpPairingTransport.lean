import YangMillsUniqueness.Geometry.MetricChartPairingLocalization

/-! Actual L2 one-form and two-tensor metric pairing transport.
The same bounded chart pullback classes occur in the transformed
integrals, whose integrability follows from genuine change of variables.
Supported physical tests give the exact full pairing identities. -/

namespace YangMillsUniqueness.Geometry.NormalizedMetricLpPairingTransport
noncomputable section
open Bundle Manifold MeasureTheory Set Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open MetricPatchWeakPairing NormalizedMetricPointwisePairing C2ChartCoefficients
open scoped Bundle ContDiff Topology ENNReal Matrix
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {rank : ℕ} {p q : M} {b : Domain} {r : ℝ} (s : IntrinsicMetricPatch.Patch p)
  (d : NormalizedChartTransitionWindow.Data p q b r)
local notation "w" => NormalizedChartTransitionWindow.window d
variable (hImage : (NormalizedChartTransitionWindow.window d).toWindow.image⊆s.U)

include hImage in
theorem imageMeasure_le : (NormalizedChartTransitionWindow.window d).toWindow.targetMeasure≤domainMeasure s.U := by
  change (volume : Measure Domain).restrict (NormalizedChartTransitionWindow.window d).toWindow.image≤volume.restrict s.U
  exact Measure.restrict_mono_set volume hImage

def onePull : Lp (CoefficientFiber rank) 2 (domainMeasure s.U) →L[ℝ] Lp (CoefficientFiber rank) 2 (w).sourceMeasure :=
  NonlinearChartDifferential.pullL (w).toWindow (imageMeasure_le s d hImage) 2 (by norm_num)

def twoPull : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure s.U) →L[ℝ]
    Lp (HilbertCurvature.TensorFiber rank) 2 (w).sourceMeasure :=
  CompactChartOperator.pullL (w).toWindow (principalField w) (principalField_continuousOn w)
    (imageMeasure_le s d hImage) 2 (by norm_num)

theorem onePull_ae (A : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) :
    onePull s d hImage A =ᵐ[(w).sourceMeasure] fun y =>
      MetricDensityPullback.act (NormalizedTransitionMetric.jacobianMatrix p q y)ᵀ (A ((w).chart y)) := by
  filter_upwards [NonlinearChartDifferential.pullL_ae (w).toWindow (imageMeasure_le s d hImage) 2 (by norm_num) A,
    ae_restrict_mem (w).open_patch.measurableSet] with y he hy
  change onePull s d hImage A y=_ at he
  rw [he,NonlinearChartMeasure.point_eq _ ((w).patch_source hy)]
  exact (covector_action d y _).symm

theorem twoPull_ae (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure s.U)) :
    twoPull s d hImage F =ᵐ[(w).sourceMeasure] fun y => principal (jacobian w y) (F ((w).chart y)) := by
  filter_upwards [CompactChartOperator.pullL_ae (w).toWindow (principalField w) (principalField_continuousOn w)
      (imageMeasure_le s d hImage) 2 (by norm_num) F,ae_restrict_mem (w).open_patch.measurableSet] with y he hy
  change twoPull s d hImage F y=_ at he
  rw [he,NonlinearChartMeasure.point_eq _ ((w).patch_source hy)]
  rfl

theorem twoPull_components (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure s.U)) :
    ∀ᵐ y ∂(w).sourceMeasure,(fun i k => twoPull s d hImage F y i k)=
      TwoFormPiolaAlgebra.action (NormalizedTransitionMetric.jacobianMatrix p q y)ᵀ (fun i k => F ((w).chart y) i k) := by
  filter_upwards [twoPull_ae s d hImage F] with y he
  rw [he]
  exact tensor_action d y _

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

theorem one_integrable (A B : OneSpace (V := MatrixFiber rank) s) :
    Integrable (fun y => one (NormalizedChartMetric.metric q y) (onePull s d hImage A y) (onePull s d hImage B y)) (w).sourceMeasure := by
  have hi := (MetricChartPairingLocalization.one_integrable s A B).mono_measure (imageMeasure_le s d hImage)
  apply (SupportedChartIntegral.integrable_pull (w).toWindow _ hi).congr
  filter_upwards [onePull_ae s d hImage A,onePull_ae s d hImage B,ae_restrict_mem (w).open_patch.measurableSet] with y hA hB hy
  rw [hA,hB,one_pullback d ((w).patch_compact hy),NormalizedTransitionDensity.jacobian_det]
  rfl

theorem two_integrable (F H : TwoSpace (V := MatrixFiber rank) s) :
    Integrable (fun y => two (NormalizedChartMetric.metric q y) (fun i k => twoPull s d hImage F y i k)
      (fun i k => twoPull s d hImage H y i k)) (w).sourceMeasure := by
  have hi := (MetricChartPairingLocalization.two_integrable s F H).mono_measure (imageMeasure_le s d hImage)
  apply (SupportedChartIntegral.integrable_pull (w).toWindow _ hi).congr
  filter_upwards [twoPull_components s d hImage F,twoPull_components s d hImage H,ae_restrict_mem (w).open_patch.measurableSet] with y hF hH hy
  rw [hF,hH,two_pullback d ((w).patch_compact hy),NormalizedTransitionDensity.jacobian_det]
  rfl

theorem one_pair_transport (A B : OneSpace (V := MatrixFiber rank) s)
    (hB : ∀ᵐ x ∂domainMeasure s.U,x∉(w).toWindow.image → B x=0) :
    onePair s A B=∫ y,one (NormalizedChartMetric.metric q y) (onePull s d hImage A y) (onePull s d hImage B y) ∂(w).sourceMeasure := by
  rw [MetricChartPairingLocalization.one_to_image s (w).toWindow hImage A B hB,one_integral_image d A B]
  apply integral_congr_ae
  filter_upwards [onePull_ae s d hImage A,onePull_ae s d hImage B] with y hA hB
  rw [hA,hB]

theorem two_pair_transport (F H : TwoSpace (V := MatrixFiber rank) s)
    (hH : ∀ᵐ x ∂domainMeasure s.U,x∉(w).toWindow.image → H x=0) :
    twoPair s F H=∫ y,two (NormalizedChartMetric.metric q y) (fun i k => twoPull s d hImage F y i k)
      (fun i k => twoPull s d hImage H y i k) ∂(w).sourceMeasure := by
  rw [MetricChartPairingLocalization.two_to_image s (w).toWindow hImage F H hH,
    two_integral_image d (fun x i k => F x i k) (fun x i k => H x i k)]
  apply integral_congr_ae
  filter_upwards [twoPull_components s d hImage F,twoPull_components s d hImage H] with y hF hH
  rw [hF,hH]

end
end YangMillsUniqueness.Geometry.NormalizedMetricLpPairingTransport
