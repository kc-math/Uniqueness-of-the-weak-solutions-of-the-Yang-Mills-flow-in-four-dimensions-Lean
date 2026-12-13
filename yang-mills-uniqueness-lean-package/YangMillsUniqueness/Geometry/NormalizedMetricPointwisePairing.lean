import YangMillsUniqueness.Geometry.OneFormPiolaPairing
import YangMillsUniqueness.Geometry.NormalizedWindowTwoFormFlux

/-! Exact spatial metric pairings on the actual normalized chart.
Both the one-form contraction and the half-normalized two-form
contraction obey actual change of variables with the same metric. -/

namespace YangMillsUniqueness.Geometry.NormalizedMetricPointwisePairing
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open MetricDensityPullback NormalizedTransitionMetric
open scoped Bundle ContDiff Topology Matrix BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
variable {rank : ℕ}

def one (G : Mat) (A B : CoefficientFiber rank) : ℝ := inner ℝ (act (flux G) A) B
def two (G : Mat) (F H : TwoFormPiolaAlgebra.Form (MatrixFiber rank)) : ℝ :=
  (1/2 : ℝ)*TwoFormPiolaAlgebra.pairing (TwoFormPiolaAlgebra.flux G F) H

theorem one_apply (G : Mat) (A B : CoefficientFiber rank) :
    one G A B=density G*(∑ i : Fin 4,∑ j : Fin 4,G⁻¹ i j*inner ℝ (A i) (B j)) := by
  rw [one,PiLp.inner_apply]
  simp only [act_apply,flux_apply,sum_inner,real_inner_smul_left,density]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum,mul_assoc]

theorem two_apply (G : Mat) (F H : TwoFormPiolaAlgebra.Form (MatrixFiber rank)) :
    two G F H=density G*((1/2 : ℝ)*(∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,∑ l : Fin 4,
      (G⁻¹ i j*G⁻¹ k l)*inner ℝ (F i k) (H j l))) := by
  let β := fun i k j l : Fin 4 => density G*(G⁻¹ i j*G⁻¹ k l)
  have he : density G*((1/2 : ℝ)*(∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,∑ l : Fin 4,
      (G⁻¹ i j*G⁻¹ k l)*inner ℝ (F i k) (H j l))) =
      (1/2 : ℝ)*(∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,∑ l : Fin 4,β i k j l*inner ℝ (F i k) (H j l)) := by
    rw [mul_left_comm]
    simp only [β,Finset.mul_sum,mul_assoc]
  have hflux : MetricFluxAlgebra.flux β F=TwoFormPiolaAlgebra.flux G F :=
    funext (fun j => funext (fun l => (TwoFormPiolaAlgebra.flux_apply G F j l).symm))
  have hsum : (∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,∑ l : Fin 4,β i k j l*inner ℝ (F i k) (H j l)) =
      TwoFormPiolaAlgebra.pairing (TwoFormPiolaAlgebra.flux G F) H := by
    have h₁ := MetricFluxAlgebra.interleaved_sum (fun i k j l : Fin 4 => β i k j l*inner ℝ (F i k) (H j l))
    have h₂ := MetricFluxAlgebra.contraction β F H
    rw [hflux] at h₂
    exact h₁.trans h₂
  exact (congrArg (fun z : ℝ => (1/2 : ℝ)*z) hsum).symm.trans he.symm

theorem one_zero_right (G : Mat) (A : CoefficientFiber rank) : one G A 0=0 := by
  rw [one,inner_zero_right]

theorem two_zero_right (G : Mat) (F : TwoFormPiolaAlgebra.Form (MatrixFiber rank)) :
    two G F (fun _ _ => 0)=0 := by
  simp only [two,TwoFormPiolaAlgebra.pairing,inner_zero_right,Finset.sum_const_zero,mul_zero]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {p q : M} {b : Domain} {r : ℝ} (d : NormalizedChartTransitionWindow.Data p q b r)

theorem covector_action (y : Domain) (A : CoefficientFiber rank) :
    act (jacobianMatrix p q y)ᵀ A =
      NonlinearChartDifferential.action (fderiv ℝ (NormalizedChartTransitionWindow.window d).chart y) A := by
  apply PiLp.ext
  intro i
  simp only [act_apply,Matrix.transpose_apply,window_jacobian p q d,
    C2ChartCoefficients.jacobian,NonlinearChartDifferential.action_apply]

theorem tensor_action (y : Domain) (F : HilbertCurvature.TensorFiber rank) :
    (fun i k => C2ChartCoefficients.principal (C2ChartCoefficients.jacobian (NormalizedChartTransitionWindow.window d) y) F i k)=
      TwoFormPiolaAlgebra.action (jacobianMatrix p q y)ᵀ (fun i k => F i k) := by
  funext i k
  simp only [C2ChartCoefficients.principal_apply,TwoFormPiolaAlgebra.action_apply,
    Matrix.transpose_apply,window_jacobian p q d]

theorem one_pullback {y : Domain} (hy : y∈(NormalizedChartTransitionWindow.window d).K)
    (A B : CoefficientFiber rank) :
    one (NormalizedChartMetric.metric q y) (act (jacobianMatrix p q y)ᵀ A) (act (jacobianMatrix p q y)ᵀ B)=
      |(jacobianMatrix p q y).det| * one (ManifoldTangentMetric.metric p ((NormalizedChartTransitionWindow.window d).chart y)) A B := by
  rw [one,metric_pullback p q (d.source hy)]
  exact OneFormPiolaPairing.pairing_pullback _ _ (NormalizedTransitionDensity.jacobian_unit d hy) A B

theorem two_pullback {y : Domain} (hy : y∈(NormalizedChartTransitionWindow.window d).K)
    (F H : TwoFormPiolaAlgebra.Form (MatrixFiber rank)) :
    two (NormalizedChartMetric.metric q y) (TwoFormPiolaAlgebra.action (jacobianMatrix p q y)ᵀ F)
      (TwoFormPiolaAlgebra.action (jacobianMatrix p q y)ᵀ H)=
      |(jacobianMatrix p q y).det| * two (ManifoldTangentMetric.metric p ((NormalizedChartTransitionWindow.window d).chart y)) F H := by
  rw [two,metric_pullback_window d hy,TwoFormPiolaAlgebra.pairing_flux_pullback _ _ (NormalizedTransitionDensity.jacobian_unit d hy)]
  dsimp only [two]
  ring

theorem one_integral_image (A B : Domain → CoefficientFiber rank) :
    (∫ x,one (ManifoldTangentMetric.metric p x) (A x) (B x)
      ∂(NormalizedChartTransitionWindow.window d).toWindow.targetMeasure) =
    ∫ y,one (NormalizedChartMetric.metric q y)
      (act (jacobianMatrix p q y)ᵀ (A ((NormalizedChartTransitionWindow.window d).chart y)))
      (act (jacobianMatrix p q y)ᵀ (B ((NormalizedChartTransitionWindow.window d).chart y)))
        ∂(NormalizedChartTransitionWindow.window d).sourceMeasure := by
  rw [(NormalizedChartTransitionWindow.window d).toWindow.integral_image]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (NormalizedChartTransitionWindow.window d).open_patch.measurableSet] with y hy
  rw [one_pullback d ((NormalizedChartTransitionWindow.window d).patch_compact hy),NormalizedTransitionDensity.jacobian_det]
  rfl

theorem two_integral_image (F H : Domain → TwoFormPiolaAlgebra.Form (MatrixFiber rank)) :
    (∫ x,two (ManifoldTangentMetric.metric p x) (F x) (H x)
      ∂(NormalizedChartTransitionWindow.window d).toWindow.targetMeasure) =
    ∫ y,two (NormalizedChartMetric.metric q y)
      (TwoFormPiolaAlgebra.action (jacobianMatrix p q y)ᵀ (F ((NormalizedChartTransitionWindow.window d).chart y)))
      (TwoFormPiolaAlgebra.action (jacobianMatrix p q y)ᵀ (H ((NormalizedChartTransitionWindow.window d).chart y)))
        ∂(NormalizedChartTransitionWindow.window d).sourceMeasure := by
  rw [(NormalizedChartTransitionWindow.window d).toWindow.integral_image]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (NormalizedChartTransitionWindow.window d).open_patch.measurableSet] with y hy
  rw [two_pullback d ((NormalizedChartTransitionWindow.window d).patch_compact hy),NormalizedTransitionDensity.jacobian_det]
  rfl

end
end YangMillsUniqueness.Geometry.NormalizedMetricPointwisePairing
