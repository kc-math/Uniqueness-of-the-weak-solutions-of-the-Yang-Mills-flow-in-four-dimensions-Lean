import YangMillsUniqueness.Geometry.ManifoldChristoffelTransport
import YangMillsUniqueness.Spatial.NonlinearChartDifferential

/-! The Christoffel correction cancels the actual Hessian of a pulled-back one-form. -/

namespace YangMillsUniqueness.Geometry.ChristoffelHessianCancellation
noncomputable section
open Spatial Spatial.WeakCoulombAlignment HilbertCurvature Spatial.C2ChartCoefficients
open MetricChristoffelCurvature
open scoped BigOperators
set_option maxHeartbeats 2500000
variable {rank : ℕ}

def gamma (C : Fin 4 → Fin 4 → Fin 4 → ℝ) (A : CoefficientFiber rank) : TensorFiber rank :=
  lower (fun a i k => C k i a) A

theorem gamma_action (L : Domain →L[ℝ] Domain) (H B C : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hC : ∀ a i b, (∑ k : Fin 4, B k i a * (L (EuclideanSpace.single k 1)) b) =
      H a i b + ∑ c : Fin 4, ∑ d : Fin 4,
        (L (EuclideanSpace.single a 1)) c * (L (EuclideanSpace.single i 1)) d * C b d c)
    (A : CoefficientFiber rank) :
    gamma B (NonlinearChartDifferential.action L A) =
      lower H A + principal (fun i a => (L (EuclideanSpace.single i 1)) a) (gamma C A) := by
  apply PiLp.ext
  intro a
  apply PiLp.ext
  intro i
  simp only [gamma, lower_apply, NonlinearChartDifferential.action_apply, Finset.smul_sum,
    smul_smul, PiLp.add_apply, principal_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, hC a i, add_smul, Finset.sum_add_distrib]
  congr 1
  simp only [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]

open Bundle Manifold Set Filter ManifoldTangentMetric ManifoldSobolevChart
open scoped Bundle ContDiff Topology
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p q : M) (w : Window2)
  (hS : w.chart.source ⊆ (transition p q).source)
  (hA : EqOn w.chart (transition p q) w.chart.source)

include hS hA in
theorem actual_gamma_action {y : Domain} (hy : y ∈ w.chart.source) (A : CoefficientFiber rank) :
    gamma (christoffel (metric p) y) (NonlinearChartDifferential.action (fderiv ℝ w.chart y) A) =
      lower (hessian w y) A + principal (jacobian w y) (gamma (christoffel (metric q) (w.chart y)) A) := by
  apply gamma_action
  intro a i b
  have hc := ManifoldChristoffelTransport.christoffel_law p q w hS hA hy i a b
  rw [Spatial.C2ChartCalculus.hessian_symm w hy i a, Finset.sum_comm] at hc
  simpa only [mul_comm, jacobian] using hc

end
end YangMillsUniqueness.Geometry.ChristoffelHessianCancellation
