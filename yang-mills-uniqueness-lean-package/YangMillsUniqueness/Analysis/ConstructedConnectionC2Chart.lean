import YangMillsUniqueness.Spatial.C2ChartWeakCurvature
import YangMillsUniqueness.Analysis.ConstructedGaugeChartSobolev

/-!
# The same constructed connection path has its C2-chart H1 derivatives

The transported one-form is the previously constructed connection class.
Its full spatial derivative retains the actual Hessian term, is continuous
in spatial L2, and has its strong initial trace. Actual weak curvature is
the two-Jacobian transport of the existing source curvature.
-/

namespace YangMillsUniqueness.ConstructedConnectionC2Chart
noncomputable section
open MeasureTheory Geometry Spatial Set Filter Metric
open WeakCoulombAlignment HilbertCurvature C2ChartCoefficients
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

variable (w : Window2) {rank : ℕ} {c : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank}
  {hT : 0 < T} (hw : w.toWindow.image ⊆ ball c r)
  {A : C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))}
  {F : C(Icc (0 : ℝ) T, Lp (TensorFiber rank) 2 (domainMeasure (ball c r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G c r T ρ hT A F S₀ W)

def gradient (t : Icc (0 : ℝ) T) : Lp (TensorFiber rank) 2 w.sourceMeasure :=
  C2ChartOneForm.gradient w hw (O.node t).connection.two (O.node t).connection.tensor

theorem weakGradient (hr : 0 < r) (t : Icc (0 : ℝ) T) (i : Fin 4) :
    WeakGradient w.U
      (WeakSobolevClosed.coefficientProjection w.U i
        (ConstructedGaugeChartSobolev.connectionTwo w.toWindow hw O t))
      (C2ChartOneForm.row w.sourceMeasure i (gradient w hw O t)) :=
  C2ChartOneForm.weakGradient w hw hr (O.node t).connection.values (O.node t).connection.gradient
    (O.node t).connection.weak_gradient i

theorem source_tensor_continuous : Continuous (fun t : Icc (0 : ℝ) T => (O.node t).connection.tensor) := by
  have h := (WithLp.prodContinuousLinearEquiv 2 ℝ _ _ :
      WithLp 2 (Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) ×
        Lp (TensorFiber rank) 2 (domainMeasure (ball c r))) ≃L[ℝ]
      Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) ×
        Lp (TensorFiber rank) 2 (domainMeasure (ball c r))).continuous.comp O.graph_continuous
  exact h.snd

theorem gradient_continuous : Continuous (gradient w hw O) :=
  ((C2ChartOneForm.principalPull w hw).continuous.comp (source_tensor_continuous O)).add
    ((C2ChartOneForm.lowerPull w hw).continuous.comp (ConstructedGaugeChartSobolev.source_connectionTwo_continuous O))

theorem strong_initial_trace : Tendsto (gradient w hw O)
    (𝓝[{t : Icc (0 : ℝ) T | 0 < (t : ℝ)}] ⟨0, le_rfl, hT.le⟩)
    (𝓝 (gradient w hw O ⟨0, le_rfl, hT.le⟩)) :=
  ((gradient_continuous w hw O).tendsto _).mono_left inf_le_left

def curvature (t : Icc (0 : ℝ) T) : Lp (TensorFiber rank) 2 w.sourceMeasure :=
  C2ChartOneForm.principalPull w hw (O.node t).connection.curvature

theorem weakCurvature (hr : 0 < r) (t : Icc (0 : ℝ) T) :
    WeakExterior.WeakCurvature w.U (ConstructedGaugeChartSobolev.connectionTwo w.toWindow hw O t)
      (curvature w hw O t) := by
  have he : WeakConnectionSobolev.valueFour c hr (O.node t).connection.values
      (O.node t).connection.gradient (O.node t).connection.weak_gradient = (O.node t).connection.four :=
    Lp.ext ((WeakConnectionSobolev.valueFour_ae c hr _ _ _).trans (O.node t).connection.four_ae.symm)
  have h := C2ChartWeakCurvature.weakCurvature w hw hr (O.node t).connection.values
    (O.node t).connection.gradient (O.node t).connection.weak_gradient
  change WeakExterior.WeakCurvature w.U _
    (C2ChartOneForm.principalPull w hw (HilbertCurvature.curvature
      (WeakConnectionSobolev.valueFour c hr _ _ _) (O.node t).connection.gradient)) at h
  rw [he] at h
  exact h

theorem norm_gradient_le (t : Icc (0 : ℝ) T) :
    ‖gradient w hw O t‖ ≤
      (CompactChartOperator.bound w.toWindow (principalField (rank := rank) w) * NonlinearChartLp.pullBound w.toWindow 2) *
        ‖(O.node t).connection.tensor‖ +
      (CompactChartOperator.bound w.toWindow (lowerField (rank := rank) w) * NonlinearChartLp.pullBound w.toWindow 2) *
        ‖(O.node t).connection.two‖ := C2ChartOneForm.norm_gradient_le w hw _ _

end
end YangMillsUniqueness.ConstructedConnectionC2Chart
