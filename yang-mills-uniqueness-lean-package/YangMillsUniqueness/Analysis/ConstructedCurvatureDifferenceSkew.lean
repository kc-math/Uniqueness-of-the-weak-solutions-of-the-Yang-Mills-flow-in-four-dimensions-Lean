import YangMillsUniqueness.Analysis.ConstructedCovariantCurvatureDifference
import YangMillsUniqueness.Analysis.ConstructedCurvatureTensorSkew

/-! Antisymmetry of the SAME constructed curvature difference and
its first-connection covariant derivative is a conclusion. -/

namespace YangMillsUniqueness.ConstructedCurvatureDifferenceSkew
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment HilbertCurvature
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A B : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F H : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W Z : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (U : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (V : ConstructedCoulombTemporal.Output G b r T ρ hT B H S₀ Z)
  (hU : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t))
  (hV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (B t))
  (hr : 0<r)
local notation "μ" => domainMeasure (ball b r)


theorem value_skew (t : ℝ) (i j : Fin 4) :
    ConstructedCovariantCurvatureDifference.value U V i j t=
      -ConstructedCovariantCurvatureDifference.value U V j i t := by
  have hU : ConstructedCurvatureGradientFields.value U i j t=
      -ConstructedCurvatureGradientFields.value U j i t := ConstructedCompactCurvatureHodge.values_skew U t i j
  have hV : ConstructedCurvatureGradientFields.value V i j t=
      -ConstructedCurvatureGradientFields.value V j i t := ConstructedCompactCurvatureHodge.values_skew V t i j
  simp only [ConstructedCovariantCurvatureDifference.value,hU,hV]
  abel

theorem ordinary_skew (t : ℝ) (i j : Fin 4) :
    ConstructedCovariantCurvatureDifference.ordinary U V hU hV hr i j t=
      -ConstructedCovariantCurvatureDifference.ordinary U V hU hV hr j i t := by
  simp only [ConstructedCovariantCurvatureDifference.ordinary,
    ConstructedCurvatureTensorSkew.gradient_skew U hU hr t i j,
    ConstructedCurvatureTensorSkew.gradient_skew V hV hr t i j]
  abel

theorem critical_skew (t : ℝ) (i j : Fin 4) :
    ConstructedCovariantCurvatureDifference.critical U V hU hV hr i j t=
      -ConstructedCovariantCurvatureDifference.critical U V hU hV hr j i t := by
  simp only [ConstructedCovariantCurvatureDifference.critical,
    ConstructedCurvatureTensorSkew.critical_skew U hU hr t i j,
    ConstructedCurvatureTensorSkew.critical_skew V hV hr t i j]
  abel

theorem relative_skew (t : ℝ) (i j : Fin 4) :
    ConstructedCovariantCurvatureDifference.relative U V hU hV hr i j t=
      -ConstructedCovariantCurvatureDifference.relative U V hU hV hr j i t := by
  simp only [ConstructedCovariantCurvatureDifference.relative,ordinary_skew U V hU hV hr t i j,
    critical_skew U V hU hV hr t i j,map_neg,neg_add]

theorem value_skew_ae (t : ℝ) : ∀ᵐ x ∂μ,∀ i j,
    ConstructedCovariantCurvatureDifference.value U V i j t x=
      -ConstructedCovariantCurvatureDifference.value U V j i t x := by
  filter_upwards [ae_all_iff.mpr (fun i : Fin 4 => ae_all_iff.mpr (fun j : Fin 4 =>
    Lp.coeFn_neg (ConstructedCovariantCurvatureDifference.value U V j i t)))] with x hn
  intro i j
  exact (congrArg (fun F : Lp (MatrixFiber rank) 2 μ => F x) (value_skew U V t i j)).trans (hn i j)

theorem relative_skew_ae (t : ℝ) : ∀ᵐ x ∂μ,∀ i j m,
    ConstructedCovariantCurvatureDifference.relative U V hU hV hr i j t x m=
      -ConstructedCovariantCurvatureDifference.relative U V hU hV hr j i t x m := by
  filter_upwards [ae_all_iff.mpr (fun i : Fin 4 => ae_all_iff.mpr (fun j : Fin 4 =>
    Lp.coeFn_neg (ConstructedCovariantCurvatureDifference.relative U V hU hV hr j i t)))] with x hn
  intro i j m
  exact congrArg (fun C : CoefficientFiber rank => C m)
    ((congrArg (fun C : Lp (CoefficientFiber rank) 2 μ => C x) (relative_skew U V hU hV hr t i j)).trans (hn i j))

end
end YangMillsUniqueness.ConstructedCurvatureDifferenceSkew
