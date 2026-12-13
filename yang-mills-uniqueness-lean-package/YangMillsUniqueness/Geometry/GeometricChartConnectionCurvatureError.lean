import YangMillsUniqueness.Geometry.GeometricCurvatureCriticalTime
import YangMillsUniqueness.Geometry.GeometricCurvatureTestTimeEvolution
import YangMillsUniqueness.Analysis.ConstructedGeneratorDifferenceEstimate

/-! The actual pulled connection-difference times second-flow curvature
error is controlled by the SAME original-ball curvature difference and a
genuinely unweighted L1 coefficient. No smaller-cutoff norm is substituted. -/
namespace YangMillsUniqueness.Geometry.GeometricChartConnectionCurvatureError
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
section Chart
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A B : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F H : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W Z : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (U : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (V : ConstructedCoulombTemporal.Output G b r T ρ hT B H S₀ Z)
  (hp : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (B t))
  (hr : 0<r) (w : C2ChartCoefficients.Window2)
  (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source) (hw : w.toWindow.image⊆ball b r)

def pullConstant : ℝ := NonlinearChartDifferential.bound rank w.toWindow*NonlinearChartLp.pullBound w.toWindow 4

theorem pullConstant_nonneg : 0≤pullConstant (rank := rank) w :=
  mul_nonneg (NonlinearChartDifferential.bound_nonneg w.toWindow) ENNReal.toReal_nonneg

def connectionDifference (t : ℝ) : Lp (CoefficientFiber rank) 4 w.sourceMeasure :=
  ConstructedCurvatureChartCovariant.connectionFour U w hw t-ConstructedCurvatureChartCovariant.connectionFour V w hw t

include hr in
theorem norm_connectionDifference_le (hρ : 8*CoulombBallSobolev.criticalConstant*ρ≤1) (t : ℝ) :
    ‖connectionDifference U V w hw t‖≤
      (2*CoulombBallSobolev.criticalConstant*pullConstant (rank := rank) w)*
        ‖ConstructedGeneratorDifferenceFields.curvatureDifference U V t‖ := by
  have hpull := NonlinearChartDifferential.norm_pullL_le w.toWindow
    (ConstructedGaugeChart.image_measure_le w.toWindow hw) 4 (by norm_num)
      (ConstructedGeneratorDifferenceFields.connectionDifference U V t)
  have hc := ConstructedGeneratorDifferenceEstimate.connection_difference_bound U V hr hρ t
  have he : connectionDifference U V w hw t=NonlinearChartDifferential.pullL w.toWindow
      (ConstructedGaugeChart.image_measure_le w.toWindow hw) 4 (by norm_num)
        (ConstructedGeneratorDifferenceFields.connectionDifference U V t) := by
    simp only [connectionDifference,ConstructedCurvatureChartCovariant.connectionFour,
      ConstructedGaugeChartSobolev.connectionFour,ConstructedGeneratorDifferenceFields.connectionDifference,map_sub]
  rw [he]
  calc
    _ ≤ pullConstant (rank := rank) w*‖ConstructedGeneratorDifferenceFields.connectionDifference U V t‖ := hpull
    _ ≤ pullConstant (rank := rank) w*(2*CoulombBallSobolev.criticalConstant*
        ‖ConstructedGeneratorDifferenceFields.curvatureDifference U V t‖) :=
      mul_le_mul_of_nonneg_left hc (pullConstant_nonneg w)
    _ = _ := by ring

def coefficient (t : ℝ) : ℝ :=
  (64*CoulombBallSobolev.criticalConstant^2*(pullConstant (rank := rank) w)^2)*
    GeometricCurvatureCriticalTime.energy V hp hr w hSmooth hw t

def error (t : ℝ) : ℝ := 16*‖connectionDifference U V w hw t‖^2*
  GeometricCurvatureCriticalTime.energy V hp hr w hSmooth hw t

theorem coefficient_nonneg (t : ℝ) : 0≤coefficient V hp hr w hSmooth hw t :=
  mul_nonneg (by positivity) (GeometricCurvatureCriticalTime.energy_nonneg V hp hr w hSmooth hw t)

theorem error_nonneg (t : ℝ) : 0≤error U V hp hr w hSmooth hw t :=
  mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (GeometricCurvatureCriticalTime.energy_nonneg V hp hr w hSmooth hw t)

theorem error_stronglyMeasurable : StronglyMeasurable (error U V hp hr w hSmooth hw) := by
  have hd : StronglyMeasurable (connectionDifference U V w hw) :=
    (ConstructedCurvatureChartCovariant.connectionFour_stronglyMeasurable U w hw).sub
      (ConstructedCurvatureChartCovariant.connectionFour_stronglyMeasurable V w hw)
  have hn := hd.norm.pow 2
  exact (stronglyMeasurable_const.mul hn).mul
    (GeometricCurvatureCriticalTime.energy_stronglyMeasurable V hp hr w hSmooth hw)

theorem error_le_native (hρ : 8*CoulombBallSobolev.criticalConstant*ρ≤1) (t : ℝ) :
    error U V hp hr w hSmooth hw t≤coefficient V hp hr w hSmooth hw t*
      ‖ConstructedGeneratorDifferenceFields.curvatureDifference U V t‖^2 := by
  have hn := norm_connectionDifference_le U V hr w hw hρ t
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hE := GeometricCurvatureCriticalTime.energy_nonneg V hp hr w hSmooth hw t
  calc
    _ ≤ 16*((2*CoulombBallSobolev.criticalConstant*pullConstant (rank := rank) w)*
        ‖ConstructedGeneratorDifferenceFields.curvatureDifference U V t‖)^2*
        GeometricCurvatureCriticalTime.energy V hp hr w hSmooth hw t := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) hE
    _ = _ := by unfold coefficient;ring
end Chart

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
  (i : Index G c) {b : Domain} {r : ℝ}
  (hBU : ball b r⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
  {P₀ : DiscreteRelativeGenerator.Node G b r}
  (U : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
  (V : GeometricBallTemporalCoulomb.Output G c i hBU v hT P₀)
  (hp : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU v t))
  (hr : 0<r) (w : C2ChartCoefficients.Window2)
  (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source) (hw : w.toWindow.image⊆ball b r)

include orbitU orbitV in
theorem coefficient_integrable : IntegrableOn (coefficient V hp hr w hSmooth hw) (Icc 0 T) volume :=
  (GeometricCurvatureCriticalTime.energy_integrable G c u v hT orbitU orbitV true i hBU V hp hr w hSmooth hw).const_mul _

theorem native_difference_continuous :
    Continuous (fun t : ℝ => ‖ConstructedGeneratorDifferenceFields.curvatureDifference U V t‖^2) :=
  (GeometricCurvatureTestTimeEvolution.continuous_difference G c i hBU u v U V).norm.pow 2

include orbitU orbitV in
theorem native_error_integrable : IntegrableOn
    (fun t => coefficient V hp hr w hSmooth hw t*‖ConstructedGeneratorDifferenceFields.curvatureDifference U V t‖^2)
    (Icc 0 T) volume :=
  (coefficient_integrable G c u v hT orbitU orbitV i hBU V hp hr w hSmooth hw).mul_continuousOn
    (native_difference_continuous G c u v hT i hBU U V).continuousOn isCompact_Icc

include orbitU orbitV in
theorem error_integrable : IntegrableOn (error U V hp hr w hSmooth hw) (Icc 0 T) volume := by
  apply (native_error_integrable G c u v hT orbitU orbitV i hBU U V hp hr w hSmooth hw).mono'
    (error_stronglyMeasurable U V hp hr w hSmooth hw).aestronglyMeasurable
  exact Eventually.of_forall (fun t => by
    rw [Real.norm_of_nonneg (error_nonneg U V hp hr w hSmooth hw t)]
    exact error_le_native U V hp hr w hSmooth hw (UniformSmoothCoulombBall.absorption rank) t)

include orbitU orbitV in
theorem error_integral_le {τ : ℝ} (hτ : τ≤T) :
    (∫ t in Icc 0 τ,error U V hp hr w hSmooth hw t)≤
      ∫ t in Icc 0 τ,coefficient V hp hr w hSmooth hw t*
        ‖ConstructedGeneratorDifferenceFields.curvatureDifference U V t‖^2 := by
  have hsub : Icc (0 : ℝ) τ⊆Icc 0 T := fun _ hx => ⟨hx.1,hx.2.trans hτ⟩
  apply integral_mono_ae
    ((error_integrable G c u v hT orbitU orbitV i hBU U V hp hr w hSmooth hw).mono_set hsub)
    ((native_error_integrable G c u v hT orbitU orbitV i hBU U V hp hr w hSmooth hw).mono_set hsub)
  exact Eventually.of_forall (error_le_native U V hp hr w hSmooth hw (UniformSmoothCoulombBall.absorption rank))

end
end YangMillsUniqueness.Geometry.GeometricChartConnectionCurvatureError
