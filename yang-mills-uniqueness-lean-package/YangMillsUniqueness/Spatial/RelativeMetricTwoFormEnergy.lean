import YangMillsUniqueness.Spatial.GlobalTwoFormDifference
import YangMillsUniqueness.Spatial.CutoffCovariantCyclicEnergy
import YangMillsUniqueness.Geometry.NormalizedSmoothMetricHodge

/-! The actual full metric Hodge estimate for a difference of weak
two-forms. Its relative covariant Bianchi and divergence errors retain
exactly the connection difference times second curvature. -/
namespace YangMillsUniqueness.Spatial.RelativeMetricTwoFormEnergy
noncomputable section
open Bundle Manifold MeasureTheory Geometry Set Filter WeakCoulombAlignment
open GlobalWeakGradientLimit GlobalH1TwoFormHodge TwoFormHodgeAlgebra TwoFormPrincipalPerturbation
open scoped ENNReal Topology BigOperators Bundle ContDiff
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem cyclic_sub (D E : Gradients rank) (i j k : Fin 4) :
    CutoffCovariantCyclicEnergy.cyclic (fun i k => D i k-E i k) i j k=
      CutoffCovariantCyclicEnergy.cyclic D i j k-CutoffCovariantCyclicEnergy.cyclic E i j k := by
  simp only [CutoffCovariantCyclicEnergy.cyclic,derivative,map_sub]
  abel

theorem cyclicEnergy_sub_le (D E : Gradients rank) :
    cyclicEnergy (derivative (fun i k => D i k-E i k))≤
      2*cyclicEnergy (derivative D)+2*cyclicEnergy (derivative E) := by
  have hp (i j k : Fin 4) :
      ‖CutoffCovariantCyclicEnergy.cyclic (fun i k => D i k-E i k) i j k‖^2≤
        2*‖CutoffCovariantCyclicEnergy.cyclic D i j k‖^2+
        2*‖CutoffCovariantCyclicEnergy.cyclic E i j k‖^2 := by
    rw [cyclic_sub]
    exact norm_sub_sq_le _ _
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun k _ => hp i j k)))
  simpa only [cyclicEnergy,CutoffCovariantCyclicEnergy.cyclic,Finset.sum_add_distrib,←Finset.mul_sum] using hs

variable (F H : Values rank) (D E : Gradients rank)
  (hF : ∀ i k,WeakGradient univ (F i k) (D i k))
  (hH : ∀ i k,WeakGradient univ (H i k) (E i k))
  (a b : Lp (CoefficientFiber rank) 4 (volume : Measure Domain))
local notation "rel" => GlobalCovariantTwoFormFlux.covariant (fun i k => F i k-H i k)
  (fun i k => D i k-E i k) (GlobalTwoFormDifference.weak_sub F H D E hF hH) a
local notation "C₁" => GlobalCovariantTwoFormFlux.covariant F D hF a
local notation "C₂" => GlobalCovariantTwoFormFlux.covariant H E hH b
local notation "P" => GlobalCovariantTwoFormFlux.bracket H E hH (a-b)
local notation "K" => GlobalCovariantTwoFormFlux.criticalEnergy H E hH

theorem relative_eq_difference : rel=fun i k => (C₁ i k-C₂ i k)-P i k := by
  funext i k
  have he := GlobalTwoFormDifference.covariant_difference F H D E hF hH a b i k
  exact eq_sub_of_add_eq he.symm

theorem relative_cyclic_le : cyclicEnergy (derivative rel)≤
    2*cyclicEnergy (derivative (fun i k => C₁ i k-C₂ i k))+72*‖a-b‖^2*K := by
  rw [relative_eq_difference F H D E hF hH a b]
  have hc := cyclicEnergy_sub_le (fun i k => C₁ i k-C₂ i k) P
  have hp := GlobalCovariantTwoFormFlux.bracket_cyclic_energy_le H E hH (a-b)
  linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold ManifoldTangentMetric.I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace ManifoldTangentMetric.I x)]
  [IsContMDiffRiemannianBundle ManifoldTangentMetric.I (⊤ : ℕ∞) Domain
    (fun x : M => TangentSpace ManifoldTangentMetric.I x)]
  {p : M} {δ : ℝ} (s : NormalizedTwoFormFluxSmallness.SmallBall p δ)
local notation "B" => NormalizedSmoothTwoFormFlux.productData s

def divergenceDifferenceEnergy : ℝ := ∑ l : Fin 4,
  ‖GlobalSmoothTwoFormFlux.divergence B F C₁ l-GlobalSmoothTwoFormFlux.divergence B H C₂ l‖^2

theorem relative_divergence_le :
    (∑ l : Fin 4,‖GlobalSmoothTwoFormFlux.divergence B (fun i k => F i k-H i k) rel l‖^2)≤
      2*divergenceDifferenceEnergy F H D E hF hH a b s+8192*(1+δ)^2*‖a-b‖^2*K := by
  have hl (l : Fin 4) : GlobalSmoothTwoFormFlux.divergence B (fun i k => F i k-H i k) rel l=
      (GlobalSmoothTwoFormFlux.divergence B F C₁ l-GlobalSmoothTwoFormFlux.divergence B H C₂ l)-
      GlobalSmoothTwoFormFlux.principal B P l := by
    have he := GlobalTwoFormDifference.divergence_relative F H D E hF hH a b B l
    exact eq_sub_of_add_eq he.symm
  have hp (l : Fin 4) :
      ‖GlobalSmoothTwoFormFlux.divergence B (fun i k => F i k-H i k) rel l‖^2≤
        2*‖GlobalSmoothTwoFormFlux.divergence B F C₁ l-GlobalSmoothTwoFormFlux.divergence B H C₂ l‖^2+
        2*‖GlobalSmoothTwoFormFlux.principal B P l‖^2 := by
    rw [hl]
    exact norm_sub_sq_le _ _
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hp l)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hs
  have hL : 0≤1+δ := by linarith [s.nonneg]
  have hb := GlobalCovariantTwoFormFlux.principal_bracket_energy_le H E hH (a-b) B hL (fun _ _ _ _ => le_rfl)
  dsimp only [divergenceDifferenceEnergy]
  linarith

theorem gradient_energy_le (hFs : ∀ i k,F i k= -F k i) (hHs : ∀ i k,H i k= -H k i)
    (hsmall : 1024*δ^2≤(1/2 : ℝ))
    (ha : (48+98304*(1+δ)^2)*(SmoothBallSobolev.smoothConstant : ℝ)^2*‖a‖^2≤(1/2 : ℝ)) :
    (∑ i : Fin 4,∑ k : Fin 4,‖D i k-E i k‖^2)≤
      (16/3 : ℝ)*cyclicEnergy (derivative (fun i k => C₁ i k-C₂ i k))+
        96*divergenceDifferenceEnergy F H D E hF hH a b s+
        48*NormalizedSmoothMetricHodge.lowerEnergy s (fun i k => F i k-H i k)+
        (192+393216*(1+δ)^2)*‖a-b‖^2*K := by
  have hsk (i k : Fin 4) : F i k-H i k= -(F k i-H k i) := by rw [hFs,hHs];abel
  have he := NormalizedSmoothMetricHodge.energy_small s (fun i k => F i k-H i k) (fun i k => D i k-E i k)
    (GlobalTwoFormDifference.weak_sub F H D E hF hH) a hsk hsmall ha
  have hc := relative_cyclic_le F H D E hF hH a b
  have hd := relative_divergence_le F H D E hF hH a b s
  change (∑ i : Fin 4,∑ k : Fin 4,‖D i k-E i k‖^2)≤
    (8/3 : ℝ)*cyclicEnergy (derivative rel)+
      48*(∑ l : Fin 4,‖GlobalSmoothTwoFormFlux.divergence B (fun i k => F i k-H i k) rel l‖^2)+
      48*NormalizedSmoothMetricHodge.lowerEnergy s (fun i k => F i k-H i k) at he
  linarith

end
end YangMillsUniqueness.Spatial.RelativeMetricTwoFormEnergy
