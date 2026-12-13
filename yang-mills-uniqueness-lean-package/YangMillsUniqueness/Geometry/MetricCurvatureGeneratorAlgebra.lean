import YangMillsUniqueness.Spatial.CurvatureGeneratorCancellation
import YangMillsUniqueness.Geometry.MetricCurvatureFluxCoefficients

/-! Actual symmetric metric cross-index weights preserve generator
skew cancellation. Both tensor indices are retained; no diagonal metric
or orthonormal coordinate frame is presumed. -/
namespace YangMillsUniqueness.Geometry.MetricCurvatureGeneratorAlgebra
noncomputable section
open Bundle Manifold Set Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {J : Type*} [Fintype J]

def weighted (β : J → J → ℝ) (F H : J → MatrixFiber rank) : ℝ :=
  ∑ i,∑ j,β i j*inner ℝ (F i) (H j)

theorem weighted_add_left (β : J → J → ℝ) (F H K : J → MatrixFiber rank) :
    weighted β (fun i => F i+H i) K=weighted β F K+weighted β H K := by
  simp only [weighted,inner_add_left,mul_add,Finset.sum_add_distrib]

theorem weighted_sub_left (β : J → J → ℝ) (F H K : J → MatrixFiber rank) :
    weighted β (fun i => F i-H i) K=weighted β F K-weighted β H K := by
  simp only [weighted,inner_sub_left,mul_sub,Finset.sum_sub_distrib]

theorem cross_skew (F H s : MatrixFiber rank) (hs : MatrixFiber.transpose s= -s) :
    inner ℝ ⁅F,s⁆ H= -inner ℝ ⁅H,s⁆ F := by
  have hz := CurvatureGeneratorCancellation.skew_energy (F+H) s hs
  have hadd : ⁅F + H, s⁆ = ⁅F, s⁆ + ⁅H, s⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  simp only [hadd,inner_add_left,inner_add_right,
    CurvatureGeneratorCancellation.skew_energy F s hs,CurvatureGeneratorCancellation.skew_energy H s hs,
    zero_add,add_zero] at hz
  linarith

theorem weighted_symm (β : J → J → ℝ) (hβ : ∀ i j,β i j=β j i) (F H : J → MatrixFiber rank) :
    weighted β F H=weighted β H F := by
  rw [weighted,weighted,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hβ j i,real_inner_comm (F j) (H i)]

theorem weighted_skew (β : J → J → ℝ) (hβ : ∀ i j,β i j=β j i)
    (F : J → MatrixFiber rank) (s : MatrixFiber rank) (hs : MatrixFiber.transpose s= -s) :
    weighted β (fun i => ⁅F i,s⁆) F=0 := by
  have he : weighted β (fun i => ⁅F i,s⁆) F= -weighted β (fun i => ⁅F i,s⁆) F := by
    calc
      _ = ∑ i,∑ j,β j i*inner ℝ ⁅F j,s⁆ (F i) := Finset.sum_comm
      _ = ∑ i,∑ j,-(β i j*inner ℝ ⁅F i,s⁆ (F j)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hβ j i,cross_skew (F j) (F i) s hs,mul_neg]
      _ = _ := by simp only [weighted,Finset.sum_neg_distrib]
  linarith

theorem weighted_difference (β : J → J → ℝ) (hβ : ∀ i j,β i j=β j i)
    (F H : J → MatrixFiber rank) (s t : MatrixFiber rank) (hs : MatrixFiber.transpose s= -s) :
    weighted β (fun i => ⁅F i,s⁆) (fun i => F i-H i)-
        weighted β (fun i => ⁅H i,t⁆) (fun i => F i-H i)=
      weighted β (fun i => ⁅H i,s-t⁆) (fun i => F i-H i) := by
  rw [←weighted_sub_left]
  have he : (fun i => ⁅F i,s⁆-⁅H i,t⁆)=fun i => ⁅F i-H i,s⁆+⁅H i,s-t⁆ := by
    funext i
    simp only [Ring.lie_def]
    noncomm_ring
  rw [he,weighted_add_left,weighted_skew β hβ (fun i => F i-H i) s hs,zero_add]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  (p : M) {x : Domain} (hx : x∈(chartAt Domain p).target)

include hx in
theorem metric_weight_symmetric (i j : Fin 4×Fin 4) :
    MetricCurvatureFluxCoefficients.coefficient p i.1 i.2 j.1 j.2 x=
      MetricCurvatureFluxCoefficients.coefficient p j.1 j.2 i.1 i.2 x :=
  MetricCurvatureFluxCoefficients.transpose_pairs p hx i.1 i.2 j.1 j.2

include hx in
theorem metric_skew (F : Fin 4 → Fin 4 → MatrixFiber rank) (s : MatrixFiber rank)
    (hs : MatrixFiber.transpose s= -s) :
    weighted (fun i j : Fin 4×Fin 4 => MetricCurvatureFluxCoefficients.coefficient p i.1 i.2 j.1 j.2 x)
      (fun i => ⁅F i.1 i.2,s⁆) (fun i => F i.1 i.2)=0 :=
  weighted_skew _ (metric_weight_symmetric p hx) _ s hs

include hx in
theorem metric_difference (F H : Fin 4 → Fin 4 → MatrixFiber rank) (s t : MatrixFiber rank)
    (hs : MatrixFiber.transpose s= -s) :
    weighted (fun i j : Fin 4×Fin 4 => MetricCurvatureFluxCoefficients.coefficient p i.1 i.2 j.1 j.2 x)
        (fun i => ⁅F i.1 i.2,s⁆) (fun i => F i.1 i.2-H i.1 i.2)-
      weighted (fun i j : Fin 4×Fin 4 => MetricCurvatureFluxCoefficients.coefficient p i.1 i.2 j.1 j.2 x)
        (fun i => ⁅H i.1 i.2,t⁆) (fun i => F i.1 i.2-H i.1 i.2)=
      weighted (fun i j : Fin 4×Fin 4 => MetricCurvatureFluxCoefficients.coefficient p i.1 i.2 j.1 j.2 x)
        (fun i => ⁅H i.1 i.2,s-t⁆) (fun i => F i.1 i.2-H i.1 i.2) :=
  weighted_difference _ (metric_weight_symmetric p hx) _ _ s t hs

end
end YangMillsUniqueness.Geometry.MetricCurvatureGeneratorAlgebra
