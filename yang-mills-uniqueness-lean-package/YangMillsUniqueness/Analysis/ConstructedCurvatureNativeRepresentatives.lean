import YangMillsUniqueness.Analysis.ConstructedCurvatureGradientFields
import YangMillsUniqueness.Analysis.ConstructedCurvatureTestTimePrimitive

/-! The selected positive-time curvature values and critical classes
are the SAME native tensor components of the actual constructed path.
This identifies remainders without extending selected derivatives. -/
namespace YangMillsUniqueness.ConstructedCurvatureNativeRepresentatives
noncomputable section
open MeasureTheory Geometry Spatial Gauge Set Metric Filter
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
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
local notation "μ" => domainMeasure (ball b r)

theorem value_eq_component {t : ℝ} (ht : t∈Ioc 0 T) (i j : Fin 4) :
    ConstructedCurvatureGradientFields.value O i j t=
      CurvatureScalarTestForms.tensorCoefficient b r i j (ConstructedCurvatureTestTimePrimitive.curvature O t) := by
  rw [ConstructedCurvatureGradientFields.value_at O ht]
  apply Lp.ext
  filter_upwards [ConstructedPositiveCurvatureRegularity.component_ae O i j t,
    CurvatureScalarTestForms.tensorCoefficient_ae b r i j (ConstructedCurvatureTestTimePrimitive.curvature O t)] with x hc ht
  exact hc.trans ht.symm

variable (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
  StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t)) (hr : 0<r)

theorem critical_ae_component {t : ℝ} (ht : t∈Ioc 0 T) (i j : Fin 4) :
    ConstructedCurvatureGradientFields.critical O hpositive hr i j t =ᵐ[domainMeasure (ball b r)]
      CurvatureScalarTestForms.tensorCoefficient b r i j (ConstructedCurvatureTestTimePrimitive.curvature O t) := by
  have he := ConstructedCurvatureGradientFields.critical_ae O hpositive hr i j t
  rw [value_eq_component O ht i j] at he
  exact he

end
end YangMillsUniqueness.ConstructedCurvatureNativeRepresentatives
