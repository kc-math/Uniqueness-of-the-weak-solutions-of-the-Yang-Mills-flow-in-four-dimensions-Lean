import YangMillsUniqueness.Spatial.GlobalCovariantTwoFormFlux
import YangMillsUniqueness.Spatial.WeakCoulombSubtraction

/-! Exact identities for the SAME global weak two-forms and critical
representatives. Relative covariant gradients and full metric flux keep
the connection difference acting on the second curvature. -/
namespace YangMillsUniqueness.Spatial.GlobalTwoFormDifference
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open GlobalWeakGradientLimit GlobalH1TwoFormHodge
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (F H : Values rank) (D E : Gradients rank)
  (hF : ∀ i k,WeakGradient univ (F i k) (D i k))
  (hH : ∀ i k,WeakGradient univ (H i k) (E i k))

include hF hH in
theorem weak_sub (i k : Fin 4) : WeakGradient univ
    (F i k-H i k : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D i k-E i k : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) := by
  apply SmoothWeakGradient.weakGradient_congr (WeakCoulombSubtraction.weakGradient_sub (hF i k) (hH i k))
  · simpa only [domainMeasure,Measure.restrict_univ] using (Lp.coeFn_sub (F i k) (H i k)).symm
  · simpa only [domainMeasure,Measure.restrict_univ] using (Lp.coeFn_sub (D i k) (E i k)).symm

theorem four_sub (i k : Fin 4) :
    TwoFormCriticalHodge.four (fun i k => F i k-H i k) (fun i k => D i k-E i k)
      (weak_sub F H D E hF hH) i k=
      TwoFormCriticalHodge.four F D hF i k-TwoFormCriticalHodge.four H E hH i k := by
  apply Lp.ext
  filter_upwards [TwoFormCriticalHodge.four_ae (fun i k => F i k-H i k) (fun i k => D i k-E i k)
      (weak_sub F H D E hF hH) i k,
    Lp.coeFn_sub (F i k) (H i k),
    Lp.coeFn_sub (TwoFormCriticalHodge.four F D hF i k) (TwoFormCriticalHodge.four H E hH i k),
    TwoFormCriticalHodge.four_ae F D hF i k,TwoFormCriticalHodge.four_ae H E hH i k] with x hs hv hc hf hh
  simp only [Pi.sub_apply] at hv hc
  rw [hs,hv,hc,hf,hh]

variable (a b : Lp (CoefficientFiber rank) 4 (volume : Measure Domain))

theorem covariant_sub (i k : Fin 4) :
    GlobalCovariantTwoFormFlux.covariant (fun i k => F i k-H i k) (fun i k => D i k-E i k)
      (weak_sub F H D E hF hH) a i k=
      GlobalCovariantTwoFormFlux.covariant F D hF a i k-GlobalCovariantTwoFormFlux.covariant H E hH a i k := by
  unfold GlobalCovariantTwoFormFlux.covariant GlobalCovariantTwoFormFlux.bracket
  rw [four_sub F H D E hF hH i k,map_sub]
  exact sub_add_sub_comm (D i k) (E i k)
    (WeakNeumannSolver.bracketL volume a (TwoFormCriticalHodge.four F D hF i k))
    (WeakNeumannSolver.bracketL volume a (TwoFormCriticalHodge.four H E hH i k))

theorem covariant_difference (i k : Fin 4) :
    GlobalCovariantTwoFormFlux.covariant F D hF a i k-GlobalCovariantTwoFormFlux.covariant H E hH b i k=
      GlobalCovariantTwoFormFlux.covariant (fun i k => F i k-H i k) (fun i k => D i k-E i k)
        (weak_sub F H D E hF hH) a i k+GlobalCovariantTwoFormFlux.bracket H E hH (a-b) i k := by
  rw [covariant_sub F H D E hF hH a]
  simp only [GlobalCovariantTwoFormFlux.covariant,GlobalCovariantTwoFormFlux.bracket,
    map_sub,sub_apply]
  abel

variable (B : GlobalSmoothTwoFormFlux.Coefficients)

theorem principal_sub (D E : Gradients rank) (l : Fin 4) :
    GlobalSmoothTwoFormFlux.principal B (fun i k => D i k-E i k) l=
      GlobalSmoothTwoFormFlux.principal B D l-GlobalSmoothTwoFormFlux.principal B E l := by
  simp only [GlobalSmoothTwoFormFlux.principal,map_sub,Finset.sum_sub_distrib]

theorem lower_sub (F H : Values rank) (l : Fin 4) :
    GlobalSmoothTwoFormFlux.lower B (fun i k => F i k-H i k) l=
      GlobalSmoothTwoFormFlux.lower B F l-GlobalSmoothTwoFormFlux.lower B H l := by
  simp only [GlobalSmoothTwoFormFlux.lower,map_sub,Finset.sum_sub_distrib]

theorem divergence_sub (F H : Values rank) (D E : Gradients rank) (l : Fin 4) :
    GlobalSmoothTwoFormFlux.divergence B (fun i k => F i k-H i k) (fun i k => D i k-E i k) l=
      GlobalSmoothTwoFormFlux.divergence B F D l-GlobalSmoothTwoFormFlux.divergence B H E l := by
  rw [GlobalSmoothTwoFormFlux.divergence_split,lower_sub,principal_sub,
    GlobalSmoothTwoFormFlux.divergence_split,GlobalSmoothTwoFormFlux.divergence_split]
  abel

theorem divergence_relative (l : Fin 4) :
    GlobalSmoothTwoFormFlux.divergence B F (GlobalCovariantTwoFormFlux.covariant F D hF a) l-
      GlobalSmoothTwoFormFlux.divergence B H (GlobalCovariantTwoFormFlux.covariant H E hH b) l=
      GlobalSmoothTwoFormFlux.divergence B (fun i k => F i k-H i k)
        (GlobalCovariantTwoFormFlux.covariant (fun i k => F i k-H i k) (fun i k => D i k-E i k)
          (weak_sub F H D E hF hH) a) l+
      GlobalSmoothTwoFormFlux.principal B (GlobalCovariantTwoFormFlux.bracket H E hH (a-b)) l := by
  rw [←divergence_sub]
  have he : (fun i k => GlobalCovariantTwoFormFlux.covariant F D hF a i k-
      GlobalCovariantTwoFormFlux.covariant H E hH b i k)=
      fun i k => GlobalCovariantTwoFormFlux.covariant (fun i k => F i k-H i k) (fun i k => D i k-E i k)
        (weak_sub F H D E hF hH) a i k+GlobalCovariantTwoFormFlux.bracket H E hH (a-b) i k :=
    funext (fun i => funext (covariant_difference F H D E hF hH a b i))
  rw [he,GlobalSmoothTwoFormFlux.divergence_split,GlobalSmoothTwoFormFlux.principal_add,
    GlobalSmoothTwoFormFlux.divergence_split]
  abel

end
end YangMillsUniqueness.Spatial.GlobalTwoFormDifference
