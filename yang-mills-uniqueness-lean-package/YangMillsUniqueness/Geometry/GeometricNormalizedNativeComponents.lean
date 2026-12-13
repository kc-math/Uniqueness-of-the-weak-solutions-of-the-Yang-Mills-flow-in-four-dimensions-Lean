import YangMillsUniqueness.Geometry.GeometricNormalizedInteriorTime
import YangMillsUniqueness.Analysis.ConstructedCurvatureNativeChartValue

/-! The SAME normalized H1 time fields have the literal native-curvature
pullback representatives on their actual cutoff-one core window. -/
namespace YangMillsUniqueness.Geometry.GeometricNormalizedNativeComponents
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (O : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
  {q : M} (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r)


def window : C2ChartCoefficients.Window2 :=
  NormalizedChartTransitionWindow.window (GeometricNormalizedInteriorTime.window G c i hBU u O d)

theorem smooth : ContDiffOn ℝ (⊤ : ℕ∞) (window G c i hBU u O d).chart
    (window G c i hBU u O d).chart.source :=
  NormalizedChartTransitionWindow.window_smooth (GeometricNormalizedInteriorTime.window G c i hBU u O d)

theorem inverse_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (window G c i hBU u O d).chart.symm
    (window G c i hBU u O d).chart.target :=
  NormalizedChartTransitionWindow.inverse_smooth (CompactBundleCover.centers i) q

theorem image_ball : (window G c i hBU u O d).toWindow.image⊆ball b r :=
  NormalizedChartTransitionWindow.window_image (GeometricNormalizedInteriorTime.window G c i hBU u O d)

theorem origin_mem : (0 : Domain)∈(window G c i hBU u O d).U :=
  mem_ball_self (GeometricNormalizedInteriorTime.window_positive G c i hBU u O d)

theorem center_image : chartAt Domain (CompactBundleCover.centers i) q∈
    (window G c i hBU u O d).toWindow.image :=
  ⟨0,origin_mem G c i hBU u O d,NormalizedChartTransitionWindow.zero_value _ _⟩

variable (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
  StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hr : 0<r)

def fields (t : ℝ) : (Fin 4 × Fin 4) → GlobalSobolevGraph.Space rank := fun z =>
  GeometricNormalizedSobolevTime.path G c i hBU u O d hpositive hr z.1 z.2 t

theorem fields_value_ae {t : ℝ} (ht : t∈Ioc 0 T) (z : Fin 4 × Fin 4) :
    GlobalSobolevGraph.value (fields G c i hBU u O d hpositive hr t z) =ᵐ[
      (window G c i hBU u O d).sourceMeasure] fun y =>
      C2ChartCoefficients.principal (C2ChartCoefficients.jacobian (window G c i hBU u O d) y)
        ((O.node (projIcc 0 T hT.le t)).connection.curvature
          (NonlinearChartMeasure.point (window G c i hBU u O d).chart y)) z.1 z.2 := by
  let e := NormalizedInteriorTransitionWindow.inner (NormalizedSmallHodgeWindow.window O d (1/64 : ℝ))
  let s := NormalizedTwoFormPrincipalHodge.workingBall q
  have hc := ConstructedNormalizedInterior.value_ae O e s t z.1 z.2
  have hn := ConstructedCurvatureNativeChartValue.value_ae O (window G c i hBU u O d)
    (smooth G c i hBU u O d) (image_ball G c i hBU u O d) ht z.1 z.2
  exact hc.symm.trans hn

end
end YangMillsUniqueness.Geometry.GeometricNormalizedNativeComponents
