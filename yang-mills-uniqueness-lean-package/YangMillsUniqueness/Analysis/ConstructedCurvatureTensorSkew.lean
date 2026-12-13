import YangMillsUniqueness.Analysis.ConstructedCompactCurvatureHodge
import YangMillsUniqueness.Spatial.WeakCoulombSubtraction

/-! The SAME selected ordinary gradient, critical class and covariant
curvature gradient retain antisymmetry in the two tensor indices. Weak
gradient uniqueness proves it, so it is not a derivative premise. -/
namespace YangMillsUniqueness.ConstructedCurvatureTensorSkew
noncomputable section
open MeasureTheory Geometry Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature TwoFormHodgeAlgebra GlobalWeakGradientLimit
open scoped ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t)) (hr : 0<r)
local notation "μ" => domainMeasure (ball b r)


theorem gradient_skew (t : ℝ) (i j : Fin 4) :
    ConstructedCurvatureGradientFields.gradient O hpositive hr i j t=
      -ConstructedCurvatureGradientFields.gradient O hpositive hr j i t := by
  have hn := WeakCoulombSubtraction.weakGradient_lp_sub
    (0 : Lp (MatrixFiber rank) 2 μ) (ConstructedCurvatureGradientFields.value O j i t)
    (0 : Lp (CoefficientFiber rank) 2 μ) (ConstructedCurvatureGradientFields.gradient O hpositive hr j i t)
    (ConstructedCurvatureGradientFields.weak_gradient_zero (rank := rank) (b := b) (r := r))
    (ConstructedCurvatureGradientFields.gradient_weak O hpositive hr j i t)
  simp only [zero_sub] at hn
  have hv : ConstructedCurvatureGradientFields.value O i j t=
      -ConstructedCurvatureGradientFields.value O j i t := ConstructedCompactCurvatureHodge.values_skew O t i j
  rw [←hv] at hn
  exact LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball _ _ _
    (ConstructedCurvatureGradientFields.gradient_weak O hpositive hr i j t) hn

theorem critical_skew (t : ℝ) (i j : Fin 4) :
    ConstructedCurvatureGradientFields.critical O hpositive hr i j t=
      -ConstructedCurvatureGradientFields.critical O hpositive hr j i t := by
  have hv : ConstructedCurvatureGradientFields.value O i j t=
      -ConstructedCurvatureGradientFields.value O j i t := ConstructedCompactCurvatureHodge.values_skew O t i j
  apply Lp.ext
  filter_upwards [ConstructedCurvatureGradientFields.critical_ae O hpositive hr i j t,
    ConstructedCurvatureGradientFields.critical_ae O hpositive hr j i t,
    Lp.coeFn_neg (ConstructedCurvatureGradientFields.value O j i t),
    Lp.coeFn_neg (ConstructedCurvatureGradientFields.critical O hpositive hr j i t)] with x hi hj hvn hcn
  exact hi.trans ((congrArg (fun q : Lp (MatrixFiber rank) 2 μ => q x) hv).trans
    (hvn.trans ((congrArg (fun q : MatrixFiber rank => -q) hj).symm.trans hcn.symm)))

theorem covariant_skew (t : ℝ) (i j : Fin 4) :
    ConstructedCurvatureGradientFields.covariant O hpositive hr i j t=
      -ConstructedCurvatureGradientFields.covariant O hpositive hr j i t := by
  simp only [ConstructedCurvatureGradientFields.covariant,gradient_skew O hpositive hr t i j,
    critical_skew O hpositive hr t i j,map_neg,neg_add]

theorem covariant_skew_ae (t : ℝ) : ∀ᵐ x ∂μ,∀ i j m,
    ConstructedCurvatureGradientFields.covariant O hpositive hr i j t x m=
      -ConstructedCurvatureGradientFields.covariant O hpositive hr j i t x m := by
  filter_upwards [ae_all_iff.mpr (fun i : Fin 4 => ae_all_iff.mpr (fun j : Fin 4 =>
    Lp.coeFn_neg (ConstructedCurvatureGradientFields.covariant O hpositive hr j i t)))] with x hn
  intro i j m
  have he := congrArg (fun C : Lp (CoefficientFiber rank) 2 μ => C x) (covariant_skew O hpositive hr t i j)
  exact congrArg (fun C : CoefficientFiber rank => C m) (he.trans (hn i j))

end
end YangMillsUniqueness.ConstructedCurvatureTensorSkew
