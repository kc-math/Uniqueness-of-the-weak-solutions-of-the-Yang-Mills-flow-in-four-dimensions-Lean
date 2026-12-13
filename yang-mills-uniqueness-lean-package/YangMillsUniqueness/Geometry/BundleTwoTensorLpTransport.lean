import YangMillsUniqueness.Geometry.BundleTwoTensorTransition
import YangMillsUniqueness.Spatial.C2ChartCoefficients
import YangMillsUniqueness.Geometry.IntrinsicMetricPatch

/-! Actual bounded L2 transport of bundle covariant two-tensors. The
two tangent slots use the genuine chart Jacobian and the target fiber
uses the actual bundle coordinate change. Compact operator bounds are
constructed from those maps. No derivative or curvature is assumed. -/

namespace YangMillsUniqueness.Geometry.BundleTwoTensorLpTransport
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric IntrinsicMetricPatch ManifoldSobolevChart
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

private def actionLinear (R : MatrixFiber rank →L[ℝ] MatrixFiber rank) : TensorFiber rank →ₗ[ℝ] TensorFiber rank where
  toFun D := WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => R (D i j)))
  map_add' D F := by ext i j; exact map_add R (D i j) (F i j)
  map_smul' a D := by ext i j; exact map_smul R a (D i j)

def actionL (R : MatrixFiber rank →L[ℝ] MatrixFiber rank) : TensorFiber rank →L[ℝ] TensorFiber rank :=
  (actionLinear R).toContinuousLinearMap

theorem actionL_apply (R : MatrixFiber rank →L[ℝ] MatrixFiber rank) (D : TensorFiber rank) (i j : Fin 4) :
    actionL R D i j=R (D i j) := rfl

theorem continuous_actionL : Continuous (actionL (rank := rank)) := by
  apply continuous_clm_apply.mpr
  intro D
  change Continuous (fun R : MatrixFiber rank →L[ℝ] MatrixFiber rank =>
    WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => R (D i j))))
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j => continuous_id.clm_apply continuous_const)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  (e f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [MemTrivializationAtlas e] [MemTrivializationAtlas f]
  (w : C2ChartCoefficients.Window2) (b : Domain → M)
  (hb : ContinuousOn b w.chart.source) (hB : MapsTo b w.chart.source (e.baseSet ∩ f.baseSet))

def field (y : Domain) : TensorFiber rank →L[ℝ] TensorFiber rank :=
  actionL (e.coordChangeL ℝ f (b y))

include hb hB in
omit [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem field_continuousOn : ContinuousOn (field e f b) w.chart.source :=
  continuous_actionL.comp_continuousOn ((continuousOn_coordChange ℝ e f).comp hb hB)

def multiplyL : Lp (TensorFiber rank) 2 w.sourceMeasure →L[ℝ] Lp (TensorFiber rank) 2 w.sourceMeasure :=
  CompactChartOperator.multiplyL w.toWindow (field e f b) (field_continuousOn e f w b hb hB) 2

variable {μ : Measure Domain}

def transport (h : w.targetMeasure≤μ) : Lp (TensorFiber rank) 2 μ →L[ℝ] Lp (TensorFiber rank) 2 w.sourceMeasure :=
  (multiplyL e f w b hb hB).comp
    (CompactChartOperator.pullL w.toWindow (C2ChartCoefficients.principalField w)
      (C2ChartCoefficients.principalField_continuousOn w) h 2 (by norm_num))

omit [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem transport_ae (h : w.targetMeasure≤μ) (D : Lp (TensorFiber rank) 2 μ) :
    ∀ᵐ y ∂w.sourceMeasure, ∀ i j : Fin 4,
      transport e f w b hb hB h D y i j=e.coordChangeL ℝ f (b y)
        (C2ChartCoefficients.principal (C2ChartCoefficients.jacobian w y)
          (D (NonlinearChartMeasure.point w.chart y)) i j) := by
  filter_upwards [CompactChartOperator.multiply_ae w.toWindow (field e f b)
      (field_continuousOn e f w b hb hB) 2
      (CompactChartOperator.pullL w.toWindow (C2ChartCoefficients.principalField w)
        (C2ChartCoefficients.principalField_continuousOn w) h 2 (by norm_num) D),
    CompactChartOperator.pullL_ae w.toWindow (C2ChartCoefficients.principalField w)
      (C2ChartCoefficients.principalField_continuousOn w) h 2 (by norm_num) D] with y hf hd
  intro i j
  change transport e f w b hb hB h D y=_ at hf
  rw [hf,hd]
  rfl

omit [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem norm_transport_le (h : w.targetMeasure≤μ) (D : Lp (TensorFiber rank) 2 μ) :
    ‖transport e f w b hb hB h D‖≤‖transport e f w b hb hB h‖*‖D‖ :=
  (transport e f w b hb hB h).le_opNorm D

theorem transport_lift_ae
    (p q : M) (s : Patch q) (hE : MapsTo (chartAt Domain q).symm s.U e.baseSet)
    (hS : w.chart.source⊆(transition p q).source)
    (hA : EqOn w.chart (transition p q) w.chart.source)
    (hb : ContinuousOn (chartAt Domain p).symm w.chart.source)
    (hB : MapsTo (chartAt Domain p).symm w.chart.source (e.baseSet ∩ f.baseSet))
    (himage : w.chart '' w.U⊆s.U) (D : Lp (TensorFiber rank) 2 (domainMeasure s.U)) :
    ∀ᵐ y ∂domainMeasure w.U, ∀ i j : Fin 4,
      transport e f w (chartAt Domain p).symm hb hB (Measure.restrict_mono himage le_rfl) D y i j=
        BundleTwoTensorCoordinates.coefficients f p
          (BundleTwoTensorCoordinates.lift e q (fun y a b => D y a b)) y i j := by
  filter_upwards [transport_ae e f w (chartAt Domain p).symm hb hB
      (Measure.restrict_mono himage le_rfl) D,ae_restrict_mem w.open_patch.measurableSet] with y ht hy
  have hs := w.patch_source hy
  have heq : (w.chart : Domain → Domain)=ᶠ[𝓝 y] transition p q :=
    Filter.Eventually.mono (w.chart.open_source.mem_nhds hs) fun _ hz => hA hz
  have hi : transition p q y∈s.U := by
    rw [← hA hs]
    exact himage (mem_image_of_mem _ hy)
  intro i j
  rw [ht,NonlinearChartMeasure.point_eq _ hs,hA hs,
    BundleTwoTensorTransition.coefficients_chart e f p q _ (hS hs) (hB hs) i j]
  simp only [C2ChartCoefficients.principal_apply,C2ChartCoefficients.jacobian]
  rw [heq.fderiv_eq]
  simp_rw [BundleTwoTensorCoordinates.coefficients_lift e q _ (s.patch_target hi) (hE hi)]

end
end YangMillsUniqueness.Geometry.BundleTwoTensorLpTransport
