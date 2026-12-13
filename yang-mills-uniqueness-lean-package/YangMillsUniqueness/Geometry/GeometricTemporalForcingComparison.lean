import YangMillsUniqueness.Geometry.GeometricTemporalMetricForcing
import YangMillsUniqueness.Analysis.ConstructedCovariantCurvatureDifference

/-! A genuine pointwise comparison of the SAME two transformed physical
forcings. The metric contractions retain differentiated coefficients,
the relative covariant curvature derivative, and the connection-difference
times second-curvature commutator. This does not close curvature energy. -/

namespace YangMillsUniqueness.Geometry.GeometricTemporalForcingComparison
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open GeometricTemporalBallFields MetricCurvatureFluxCoefficients
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 180000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem project_norm_le {rank : ℕ} (w : NonlinearChartMeasure.Window) (j : Fin 4)
    (D : Lp (CoefficientFiber rank) 2 w.sourceMeasure) : ‖CompactScalarGradient.project w j D‖≤‖D‖ := by
  have hb : ‖CompactScalarGradient.project w j D‖≤1*‖D‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [CompactScalarGradient.project_ae w j D] with x he
    rw [he,one_mul]
    exact PiLp.norm_apply_le (D x) j
  simpa only [one_mul] using hb

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (U : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
  (V : GeometricBallTemporalCoulomb.Output G c i hBU v hT P₀)
  (hU : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU v t)) (hr : 0<r)
local notation "s" => GeometricBallSmoothEquation.patch G c i hBU

def comparisonBound (t : ℝ) : ℝ := ∑ l : Fin 4,∑ j : Fin 4,∑ z : MetricCurvatureFlux.Pair,
  (derivativeBound (V := MatrixFiber rank) s z.1 z.2 j l j*
      ‖ConstructedCovariantCurvatureDifference.value U V z.1 z.2 t‖+
    bound (V := MatrixFiber rank) s z.1 z.2 j l*
      (‖ConstructedCovariantCurvatureDifference.relative U V hU hV hr z.1 z.2 t‖+
        2*‖ConstructedGeneratorDifferenceFields.connectionDifference U V t‖*
          ‖ConstructedCurvatureGradientFields.critical V hV hr z.1 z.2 t‖))

theorem ae_weighted_forcing_difference_le : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    ((GeometricBallSmoothEquation.patch G c i hBU).densityLower/(GeometricBallSmoothEquation.patch G c i hBU).traceBound)*
      ‖forcing G c i hBU u U t-forcing G c i hBU v V t‖≤comparisonBound G c i hBU u v U V hU hV hr t := by
  filter_upwards [GeometricTemporalMetricForcing.ae_weighted_forcing_eq_divergence G c i hBU u U hU hr,
    GeometricTemporalMetricForcing.ae_weighted_forcing_eq_divergence G c i hBU v V hV hr] with t hUeq hVeq
  let f₁ := fun a b => ConstructedCurvatureGradientFields.value U a b t
  let f₂ := fun a b => ConstructedCurvatureGradientFields.value V a b t
  let C₁ := fun a b => ConstructedCurvatureGradientFields.covariant U hU hr a b t
  let C₂ := fun a b => ConstructedCurvatureGradientFields.covariant V hV hr a b t
  let fΔ := fun a b => f₁ a b-f₂ a b
  let CΔ := fun a b => C₁ a b-C₂ a b
  have he : MetricPatchWeakPairing.oneOperator (V := MatrixFiber rank) s (forcing G c i hBU u U t-forcing G c i hBU v V t)=
      MetricCurvatureFlux.divergence s fΔ CΔ := by
    rw [map_sub,hUeq,hVeq]
    exact (MetricCurvatureFlux.divergence_sub s f₁ f₂ C₁ C₂).symm
  have hb := MetricOneFormScalarTesting.weighted_norm_lower s (forcing G c i hBU u U t-forcing G c i hBU v V t)
  rw [he] at hb
  apply hb.trans
  apply (MetricCurvatureFlux.norm_divergence_le s fΔ CΔ).trans
  apply Finset.sum_le_sum
  intro l _
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro z _
  have hp := (project_norm_le (GeometricBallSmoothEquation.patch G c i hBU).window j (CΔ z.1 z.2)).trans
    (ConstructedCovariantCurvatureDifference.norm_difference_le U V hU hV hr z.1 z.2 t)
  exact add_le_add_right (mul_le_mul_of_nonneg_left hp (bound_nonneg (V := MatrixFiber rank) s z.1 z.2 j l)) _

theorem ae_forcing_difference_le : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    ‖forcing G c i hBU u U t-forcing G c i hBU v V t‖≤comparisonBound G c i hBU u v U V hU hV hr t/
      ((GeometricBallSmoothEquation.patch G c i hBU).densityLower/(GeometricBallSmoothEquation.patch G c i hBU).traceBound) := by
  filter_upwards [ae_weighted_forcing_difference_le G c i hBU u v U V hU hV hr] with t ht
  exact (le_div_iff₀ (div_pos (GeometricBallSmoothEquation.patch G c i hBU).densityLower_pos
    (GeometricBallSmoothEquation.patch G c i hBU).traceBound_pos)).mpr (by simpa only [mul_comm] using ht)

theorem comparisonBound_stronglyMeasurable : StronglyMeasurable (comparisonBound G c i hBU u v U V hU hV hr) := by
  have hB := ((U.four_continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := T) (h := hT.le))).stronglyMeasurable).sub
    ((V.four_continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := T) (h := hT.le))).stronglyMeasurable)
  apply Finset.stronglyMeasurable_fun_sum
  intro l _
  apply Finset.stronglyMeasurable_fun_sum
  intro j _
  apply Finset.stronglyMeasurable_fun_sum
  intro z _
  have hF := (ConstructedCurvatureGradientFields.value_stronglyMeasurable U z.1 z.2).sub
    (ConstructedCurvatureGradientFields.value_stronglyMeasurable V z.1 z.2)
  have hR := ConstructedCovariantCurvatureDifference.relative_stronglyMeasurable U V hU hV hr z.1 z.2
  have hV := ConstructedCurvatureGradientFields.critical_stronglyMeasurable V hV hr z.1 z.2
  exact (stronglyMeasurable_const.mul hF.norm).add
    (stronglyMeasurable_const.mul (hR.norm.add ((stronglyMeasurable_const.mul hB.norm).mul hV.norm)))

end
end YangMillsUniqueness.Geometry.GeometricTemporalForcingComparison
