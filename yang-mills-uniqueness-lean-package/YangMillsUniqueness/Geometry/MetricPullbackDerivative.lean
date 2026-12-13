import YangMillsUniqueness.Geometry.ChristoffelPullbackAlgebra
import YangMillsUniqueness.Spatial.C2ChartCalculus

/-! Differentiating a metric pulled back by the actual C2 chart. -/

namespace YangMillsUniqueness.Geometry.MetricPullbackDerivative
noncomputable section
open Set Spatial Spatial.WeakCoulombAlignment Spatial.C2ChartCoefficients
open ChristoffelKoszulAlgebra MetricChristoffelCurvature
open scoped BigOperators Topology
set_option maxHeartbeats 2500000

theorem linear_basis (L : Domain →L[ℝ] ℝ) (v : Domain) :
    L v = ∑ a : Fin 4, v a * L (EuclideanSpace.single a 1) := by
  have h := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  conv_lhs => rw [← h, map_sum]
  simp only [map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, smul_eq_mul]

theorem scalar_chain (w : Window2) {x : Domain} (hx : x ∈ w.chart.source)
    (f : Domain → ℝ) (hf : DifferentiableAt ℝ f (w.chart x)) (k : Fin 4) :
    fderiv ℝ (fun y => f (w.chart y)) x (EuclideanSpace.single k 1) =
      ∑ a : Fin 4, jacobian w x k a * fderiv ℝ f (w.chart x) (EuclideanSpace.single a 1) := by
  change fderiv ℝ (f ∘ w.chart) x (EuclideanSpace.single k 1) = _
  rw [fderiv_comp x hf (w.differentiable hx), ContinuousLinearMap.comp_apply]
  exact linear_basis _ _

def pullback (w : Window2) (g : MetricField) : MetricField :=
  fun y i j => ∑ a : Fin 4, ∑ b : Fin 4, jacobian w y i a * jacobian w y j b * g (w.chart y) a b

theorem derivative_raw (w : Window2) (g : MetricField) {x : Domain} (hx : x ∈ w.chart.source)
    (hg : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) (w.chart x)) (k i j : Fin 4) :
    metricDerivative (pullback w g) x k i j =
      ∑ a : Fin 4, ∑ b : Fin 4,
        ((hessian w x i k a * jacobian w x j b + jacobian w x i a * hessian w x j k b) *
          g (w.chart x) a b + (jacobian w x i a * jacobian w x j b) *
          ∑ c : Fin 4, jacobian w x k c * metricDerivative g (w.chart x) c a b) := by
  have hJ (i a : Fin 4) : DifferentiableAt ℝ (fun y => jacobian w y i a) x :=
    ((jacobian_c1 w i a).contDiffAt (w.chart.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hG (a b : Fin 4) : DifferentiableAt ℝ (fun y => g (w.chart y) a b) x :=
    (hg a b).comp x (w.differentiable hx)
  have ht (a b : Fin 4) := ((hJ i a).mul (hJ j b)).mul (hG a b)
  simp only [metricDerivative, EuclideanSpace.basisFun_apply, pullback]
  change fderiv ℝ (fun y => ∑ a : Fin 4, ∑ b : Fin 4,
    jacobian w y i a * jacobian w y j b * g (w.chart y) a b) x (EuclideanSpace.single k 1) = _
  rw [fderiv_fun_sum (A := fun a y => ∑ b : Fin 4,
    jacobian w y i a * jacobian w y j b * g (w.chart y) a b)
    (fun a _ => DifferentiableAt.fun_sum (fun b _ => ht a b))]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [fderiv_fun_sum (A := fun b y => jacobian w y i a * jacobian w y j b * g (w.chart y) a b)
    (fun b _ => ht a b)]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro b _
  have hprod : DifferentiableAt ℝ (fun y => jacobian w y i a * jacobian w y j b) x :=
    (hJ i a).mul (hJ j b)
  rw [fderiv_fun_mul hprod (hG a b), fderiv_fun_mul (hJ i a) (hJ j b)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [scalar_chain w hx (fun y => g y a b) (hg a b) k]
  simp only [hessian]
  ring

theorem raw_algebra (G J : Matrix I I ℝ) (H D : Three) (hG : ∀ a b, G a b = G b a) (k i j : I) :
    (∑ a : I, ∑ b : I,
      ((H i k a * J j b + J i a * H j k b) * G a b + (J i a * J j b) *
        ∑ c : I, J k c * D c a b)) = hPart G J H k i j + chainPart J D k i j := by
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, hPart, chainPart]
  congr 1
  · congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hG b a]
    ring
  · conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    ring

theorem derivative (w : Window2) (g : MetricField) {x : Domain} (hx : x ∈ w.chart.source)
    (hg : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) (w.chart x))
    (hs : ∀ a b, g (w.chart x) a b = g (w.chart x) b a) :
    metricDerivative (pullback w g) x = fun k i j =>
      hPart (g (w.chart x)) (jacobian w x) (hessian w x) k i j +
        chainPart (jacobian w x) (metricDerivative g (w.chart x)) k i j := by
  funext k i j
  rw [derivative_raw w g hx hg]
  exact raw_algebra _ _ _ _ hs k i j

end
end YangMillsUniqueness.Geometry.MetricPullbackDerivative
