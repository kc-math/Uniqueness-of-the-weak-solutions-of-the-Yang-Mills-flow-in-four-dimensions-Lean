import YangMillsUniqueness.Geometry.NormalizedTransitionDensity
import YangMillsUniqueness.Geometry.TwoFormPiolaAlgebra
import YangMillsUniqueness.Geometry.NormalizedTwoFormFluxSmallness

/-! Actual two-form metric flux on a normalized window, with genuine
L2 values and weak spatial derivatives. Its chart law uses the actual
normalized metric and the same two-Jacobian curvature transport. The
derivative of the metric coefficient is retained in full. -/

namespace YangMillsUniqueness.Geometry.NormalizedWindowTwoFormFlux
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open NormalizedTransitionMetric SmoothChartTwoFormH1
open scoped Bundle ContDiff Topology Matrix ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {rank : ℕ} {p q : M} {b : Domain} {r : ℝ} (d : NormalizedChartTransitionWindow.Data p q b r)

theorem coefficient_smooth (i k j l : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (NormalizedTwoFormFluxSmallness.coefficient q i k j l)
      (NormalizedChartTransitionWindow.window d).chart.source :=
  (NormalizedTwoFormFluxSmallness.coefficient_smooth (p := q) i k j l).mono (fun _y hy => hy.1)

def multiply (i k j l : Fin 4) :
    Lp (MatrixFiber rank) 2 (NormalizedChartTransitionWindow.window d).sourceMeasure →L[ℝ]
      Lp (MatrixFiber rank) 2 (NormalizedChartTransitionWindow.window d).sourceMeasure :=
  CompactScalarGradient.multiply (NormalizedChartTransitionWindow.window d).toWindow
    (NormalizedTwoFormFluxSmallness.coefficient q i k j l) (coefficient_smooth d i k j l).continuousOn 2

def flux (F : Fields rank 2 (NormalizedChartTransitionWindow.window d).U) (j l : Fin 4) :
    Lp (MatrixFiber rank) 2 (NormalizedChartTransitionWindow.window d).sourceMeasure :=
  ∑ z : Pair,multiply d z.1 z.2 j l (F z.1 z.2)

def fluxGradient (F : Fields rank 2 (NormalizedChartTransitionWindow.window d).U)
    (D : Gradients rank (NormalizedChartTransitionWindow.window d).U) (j l : Fin 4) :
    Lp (CoefficientFiber rank) 2 (NormalizedChartTransitionWindow.window d).sourceMeasure :=
  ∑ z : Pair,CompactScalarGradient.gradient (NormalizedChartTransitionWindow.window d).toWindow
    (NormalizedTwoFormFluxSmallness.coefficient q z.1 z.2 j l) (coefficient_smooth d z.1 z.2 j l)
      (F z.1 z.2) (D z.1 z.2)

theorem multiply_ae (i k j l : Fin 4)
    (F : Lp (MatrixFiber rank) 2 (NormalizedChartTransitionWindow.window d).sourceMeasure) :
    multiply d i k j l F =ᵐ[(NormalizedChartTransitionWindow.window d).sourceMeasure]
      fun y => NormalizedTwoFormFluxSmallness.coefficient q i k j l y • F y :=
  CompactScalarGradient.multiply_ae (NormalizedChartTransitionWindow.window d).toWindow _ _ 2 F

theorem flux_ae (F : Fields rank 2 (NormalizedChartTransitionWindow.window d).U) (j l : Fin 4) :
    flux d F j l =ᵐ[(NormalizedChartTransitionWindow.window d).sourceMeasure] fun y =>
      TwoFormPiolaAlgebra.flux (NormalizedChartMetric.metric q y) (fun i k => F i k y) j l := by
  filter_upwards [HilbertArrayLp.lp_sum_ae (NormalizedChartTransitionWindow.window d).sourceMeasure 2 Finset.univ
      (fun z : Pair => multiply d z.1 z.2 j l (F z.1 z.2)),
    ae_all_iff.mpr (fun z : Pair => multiply_ae d z.1 z.2 j l (F z.1 z.2))] with y hs hm
  change flux d F j l y=_ at hs
  rw [hs,TwoFormPiolaAlgebra.flux_apply]
  exact Finset.sum_congr rfl (fun z _ => hm z)

theorem weakGradient (F : Fields rank 2 (NormalizedChartTransitionWindow.window d).U)
    (D : Gradients rank (NormalizedChartTransitionWindow.window d).U)
    (hD : ∀ i k,WeakGradient (NormalizedChartTransitionWindow.window d).U (F i k) (D i k)) (j l : Fin 4) :
    WeakGradient (NormalizedChartTransitionWindow.window d).U (flux d F j l) (fluxGradient d F D j l) := by
  apply SmoothChartTwoFormH1.weakGradient_sum Finset.univ
  intro z _
  exact CompactScalarGradient.weakGradient (NormalizedChartTransitionWindow.window d).toWindow _ _
    (F z.1 z.2) (D z.1 z.2) (hD z.1 z.2)

theorem gradient_ae (F : Fields rank 2 (NormalizedChartTransitionWindow.window d).U)
    (D : Gradients rank (NormalizedChartTransitionWindow.window d).U) (j l : Fin 4) :
    fluxGradient d F D j l =ᵐ[(NormalizedChartTransitionWindow.window d).sourceMeasure] fun y =>
      WithLp.toLp 2 (fun m : Fin 4 => ∑ z : Pair,
        (testDerivative (NormalizedTwoFormFluxSmallness.coefficient q z.1 z.2 j l) y m • F z.1 z.2 y+
          NormalizedTwoFormFluxSmallness.coefficient q z.1 z.2 j l y • D z.1 z.2 y m)) := by
  filter_upwards [HilbertArrayLp.lp_sum_ae (NormalizedChartTransitionWindow.window d).sourceMeasure 2 Finset.univ
      (fun z : Pair => CompactScalarGradient.gradient (NormalizedChartTransitionWindow.window d).toWindow
        (NormalizedTwoFormFluxSmallness.coefficient q z.1 z.2 j l) (coefficient_smooth d z.1 z.2 j l) (F z.1 z.2) (D z.1 z.2)),
    ae_all_iff.mpr (fun z : Pair => CompactScalarGradient.gradient_ae (NormalizedChartTransitionWindow.window d).toWindow
      (NormalizedTwoFormFluxSmallness.coefficient q z.1 z.2 j l) (coefficient_smooth d z.1 z.2 j l) (F z.1 z.2) (D z.1 z.2))]
      with y hs hg
  change fluxGradient d F D j l y=_ at hs
  rw [hs]
  apply PiLp.ext
  intro m
  have he := map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) m)
    (fun z : Pair => CompactScalarGradient.gradient (NormalizedChartTransitionWindow.window d).toWindow
      (NormalizedTwoFormFluxSmallness.coefficient q z.1 z.2 j l) (coefficient_smooth d z.1 z.2 j l) (F z.1 z.2) (D z.1 z.2) y) Finset.univ
  change (∑ z : Pair,CompactScalarGradient.gradient (NormalizedChartTransitionWindow.window d).toWindow
      (NormalizedTwoFormFluxSmallness.coefficient q z.1 z.2 j l) (coefficient_smooth d z.1 z.2 j l) (F z.1 z.2) (D z.1 z.2) y) m =
    ∑ z : Pair,CompactScalarGradient.gradient (NormalizedChartTransitionWindow.window d).toWindow
      (NormalizedTwoFormFluxSmallness.coefficient q z.1 z.2 j l) (coefficient_smooth d z.1 z.2 j l) (F z.1 z.2) (D z.1 z.2) y m at he
  change (∑ z : Pair,CompactScalarGradient.gradient (NormalizedChartTransitionWindow.window d).toWindow
      (NormalizedTwoFormFluxSmallness.coefficient q z.1 z.2 j l) (coefficient_smooth d z.1 z.2 j l) (F z.1 z.2) (D z.1 z.2) y) m = _
  rw [he]
  exact Finset.sum_congr rfl (fun z _ => congrArg (fun v : CoefficientFiber rank => v m) (hg z))

theorem flux_chart (F : Fields rank 2 (ball b r)) (j l : Fin 4) :
    flux d (SmoothChartTwoFormH1.values (NormalizedChartTransitionWindow.window d)
      (NormalizedChartTransitionWindow.window_smooth d) (NormalizedChartTransitionWindow.window_image d) 2 (by norm_num) F) j l
      =ᵐ[(NormalizedChartTransitionWindow.window d).sourceMeasure] fun y =>
      |(jacobianMatrix p q y).det| • TwoFormPiolaAlgebra.action (jacobianMatrix p q y)⁻¹
        (TwoFormPiolaAlgebra.flux (ManifoldTangentMetric.metric p ((NormalizedChartTransitionWindow.window d).chart y))
          (fun a k => F a k (NonlinearChartMeasure.point (NormalizedChartTransitionWindow.window d).chart y))) j l := by
  let v := SmoothChartTwoFormH1.values (NormalizedChartTransitionWindow.window d)
    (NormalizedChartTransitionWindow.window_smooth d) (NormalizedChartTransitionWindow.window_image d) 2 (by norm_num) F
  filter_upwards [flux_ae d v j l,
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun k => SmoothChartTwoFormH1.values_ae
      (NormalizedChartTransitionWindow.window d) (NormalizedChartTransitionWindow.window_smooth d)
        (NormalizedChartTransitionWindow.window_image d) 2 (by norm_num) F i k)),
    ae_restrict_mem (NormalizedChartTransitionWindow.window d).open_patch.measurableSet] with y hf hv hy
  have hV : (fun a k => v a k y) = TwoFormPiolaAlgebra.action (jacobianMatrix p q y)ᵀ
      (fun a k => F a k (NonlinearChartMeasure.point (NormalizedChartTransitionWindow.window d).chart y)) := by
    funext i k
    rw [hv i k]
    simp only [TwoFormPiolaAlgebra.action_apply,Fintype.sum_prod_type,Matrix.transpose_apply,
      window_jacobian p q d,SmoothChartTwoFormCoefficients.coefficient]
  change flux d v j l y=_
  rw [hf,hV,metric_pullback p q ((NormalizedChartTransitionWindow.window d).patch_source hy)]
  exact congrArg (fun f : TwoFormPiolaAlgebra.Form (MatrixFiber rank) => f j l)
    (TwoFormPiolaAlgebra.flux_pullback (V := MatrixFiber rank) _ _
    (NormalizedTransitionDensity.jacobian_unit d ((NormalizedChartTransitionWindow.window d).patch_compact hy)) _)

theorem norm_flux_le (F : Fields rank 2 (NormalizedChartTransitionWindow.window d).U) (j l : Fin 4) :
    ‖flux d F j l‖ ≤ ∑ z : Pair,
      CompactScalarGradient.bound (V := MatrixFiber rank) (NormalizedChartTransitionWindow.window d).toWindow
        (NormalizedTwoFormFluxSmallness.coefficient q z.1 z.2 j l)*‖F z.1 z.2‖ := by
  apply (norm_sum_le Finset.univ _).trans
  exact Finset.sum_le_sum (fun z _ => CompactScalarGradient.norm_multiply_le
    (NormalizedChartTransitionWindow.window d).toWindow _ _ 2 (F z.1 z.2))

theorem norm_gradient_le (F : Fields rank 2 (NormalizedChartTransitionWindow.window d).U)
    (D : Gradients rank (NormalizedChartTransitionWindow.window d).U) (j l : Fin 4) :
    ‖fluxGradient d F D j l‖ ≤ ∑ z : Pair,∑ m : Fin 4,
      (CompactScalarGradient.bound (V := MatrixFiber rank) (NormalizedChartTransitionWindow.window d).toWindow
        (fun y => testDerivative (NormalizedTwoFormFluxSmallness.coefficient q z.1 z.2 j l) y m)*‖F z.1 z.2‖+
      CompactScalarGradient.bound (V := MatrixFiber rank) (NormalizedChartTransitionWindow.window d).toWindow
        (NormalizedTwoFormFluxSmallness.coefficient q z.1 z.2 j l)*
          ‖CompactScalarGradient.project (NormalizedChartTransitionWindow.window d).toWindow m (D z.1 z.2)‖) := by
  apply (norm_sum_le Finset.univ _).trans
  exact Finset.sum_le_sum (fun z _ => CompactScalarGradient.norm_gradient_le
    (NormalizedChartTransitionWindow.window d).toWindow _ _ (F z.1 z.2) (D z.1 z.2))

theorem covariantGradient (a : Domain → CoefficientFiber rank)
    (F : Fields rank 2 (NormalizedChartTransitionWindow.window d).U)
    (D C : Gradients rank (NormalizedChartTransitionWindow.window d).U)
    (hD : ∀ i k,WeakGradient (NormalizedChartTransitionWindow.window d).U (F i k) (D i k))
    (hC : ∀ i k,C i k =ᵐ[(NormalizedChartTransitionWindow.window d).sourceMeasure]
      fun y => D i k y+WeakNeumannSolver.coefficientBracket (a y) (F i k y)) (j l : Fin 4) :
    Gauge.WeakCovariantGauge.HasCovariantGradient (NormalizedChartTransitionWindow.window d).U a
      (flux d F j l) (fluxGradient d F C j l) := by
  apply CompactScalarGradient.sum_covariant (NormalizedChartTransitionWindow.window d).toWindow Finset.univ
  intro z _
  exact CompactScalarGradient.covariant_gradient (NormalizedChartTransitionWindow.window d).toWindow _ _ a
    (F z.1 z.2) (D z.1 z.2) (C z.1 z.2) (hD z.1 z.2) (hC z.1 z.2)

theorem stronglyMeasurable_flux {α : Type*} [MeasurableSpace α]
    (F : α → Fields rank 2 (NormalizedChartTransitionWindow.window d).U)
    (hF : ∀ i k,StronglyMeasurable (fun t => F t i k)) (j l : Fin 4) :
    StronglyMeasurable (fun t => flux d (F t) j l) := by
  apply Finset.stronglyMeasurable_fun_sum
  intro z _
  exact (multiply d z.1 z.2 j l).continuous.comp_stronglyMeasurable (hF z.1 z.2)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem pairing_chart {y : Domain} (hy : y∈(NormalizedChartTransitionWindow.window d).K)
    (F P : TwoFormPiolaAlgebra.Form (MatrixFiber rank)) :
    TwoFormPiolaAlgebra.pairing
      (TwoFormPiolaAlgebra.flux (NormalizedChartMetric.metric q y) (TwoFormPiolaAlgebra.action (jacobianMatrix p q y)ᵀ F))
      (TwoFormPiolaAlgebra.action (jacobianMatrix p q y)ᵀ P) =
      |(jacobianMatrix p q y).det| * TwoFormPiolaAlgebra.pairing
        (TwoFormPiolaAlgebra.flux (ManifoldTangentMetric.metric p ((NormalizedChartTransitionWindow.window d).chart y)) F) P := by
  rw [metric_pullback p q (d.source hy)]
  exact TwoFormPiolaAlgebra.pairing_flux_pullback _ _ (NormalizedTransitionDensity.jacobian_unit d hy) F P

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem integral_pairing_chart (F P : Domain → TwoFormPiolaAlgebra.Form (MatrixFiber rank)) :
    (∫ x,TwoFormPiolaAlgebra.pairing (TwoFormPiolaAlgebra.flux (ManifoldTangentMetric.metric p x) (F x)) (P x)
      ∂(NormalizedChartTransitionWindow.window d).toWindow.targetMeasure) =
    ∫ y,TwoFormPiolaAlgebra.pairing
      (TwoFormPiolaAlgebra.flux (NormalizedChartMetric.metric q y)
        (TwoFormPiolaAlgebra.action (jacobianMatrix p q y)ᵀ (F ((NormalizedChartTransitionWindow.window d).chart y))))
      (TwoFormPiolaAlgebra.action (jacobianMatrix p q y)ᵀ (P ((NormalizedChartTransitionWindow.window d).chart y)))
        ∂(NormalizedChartTransitionWindow.window d).sourceMeasure := by
  rw [(NormalizedChartTransitionWindow.window d).toWindow.integral_image]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (NormalizedChartTransitionWindow.window d).open_patch.measurableSet] with y hy
  rw [pairing_chart d ((NormalizedChartTransitionWindow.window d).patch_compact hy),NormalizedTransitionDensity.jacobian_det]
  rfl

end
end YangMillsUniqueness.Geometry.NormalizedWindowTwoFormFlux
