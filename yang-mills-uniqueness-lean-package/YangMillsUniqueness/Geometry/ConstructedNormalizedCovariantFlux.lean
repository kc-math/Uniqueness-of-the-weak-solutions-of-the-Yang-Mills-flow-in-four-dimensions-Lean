import YangMillsUniqueness.Geometry.ConstructedNormalizedCurvatureFlux
import YangMillsUniqueness.Analysis.ConstructedCurvatureChartCovariant
import YangMillsUniqueness.Geometry.NormalizedMetricFluxScalarTesting

/-! The SAME constructed curvature has its actual covariant metric
flux gradient and divergence on the actual normalized window. Every
metric derivative is retained. The spatial integration by parts uses
the same connection, curvature and compact tests. -/

namespace YangMillsUniqueness.Geometry.ConstructedNormalizedCovariantFlux
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Spatial Gauge Spatial.WeakCoulombAlignment ManifoldTangentMetric
open SmoothChartTwoFormH1
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {rank : ℕ} {p q : M} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t))
  (hr : 0<r) (d : NormalizedChartTransitionWindow.Data p q b r)
local notation "w" => NormalizedChartTransitionWindow.window d
local notation "hsm" => NormalizedChartTransitionWindow.window_smooth d
local notation "hw" => NormalizedChartTransitionWindow.window_image d

def connection (t : ℝ) : Lp (CoefficientFiber rank) 2 (w).sourceMeasure :=
  ConstructedCurvatureChartCovariant.connectionTwo O w hw t

def covariant (t : ℝ) : Gradients rank (w).U :=
  ConstructedCurvatureChartCovariant.covariant O hpositive hr w hsm hw t

def fluxGradient (t : ℝ) (j l : Fin 4) : Lp (CoefficientFiber rank) 2 (w).sourceMeasure :=
  NormalizedWindowTwoFormFlux.fluxGradient d (ConstructedNormalizedCurvatureFlux.curvature O d t)
    (covariant O hpositive hr d t) j l

def divergence (t : ℝ) : Lp (CoefficientFiber rank) 2 (w).sourceMeasure :=
  NormalizedMetricFluxDivergence.divergence d (ConstructedNormalizedCurvatureFlux.curvature O d t)
    (covariant O hpositive hr d t)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem covariant_ae (t : ℝ) (a k : Fin 4) : covariant O hpositive hr d t a k =ᵐ[(w).sourceMeasure]
    fun y => ConstructedNormalizedCurvatureFlux.curvatureGradient O hpositive hr d t a k y+
      WeakNeumannSolver.coefficientBracket (connection O d t y) (ConstructedNormalizedCurvatureFlux.curvature O d t a k y) :=
  ConstructedCurvatureChartCovariant.covariant_ae O hpositive hr w hsm hw t a k

theorem hasCovariantGradient (t : ℝ) (j l : Fin 4) : WeakCovariantGauge.HasCovariantGradient (w).U
    (connection O d t) (ConstructedNormalizedCurvatureFlux.flux O d t j l) (fluxGradient O hpositive hr d t j l) :=
  NormalizedWindowTwoFormFlux.covariantGradient d (connection O d t)
    (ConstructedNormalizedCurvatureFlux.curvature O d t) (ConstructedNormalizedCurvatureFlux.curvatureGradient O hpositive hr d t)
    (covariant O hpositive hr d t) (NormalizedChartTransitionWindow.curvature_weakGradient d O hpositive hr t)
    (covariant_ae O hpositive hr d t) j l

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem connection_mem (t : ℝ) : ∀ᵐ y ∂(w).sourceMeasure,∀ j,connection O d t y j∈G.lie :=
  ConstructedCurvatureChartCovariant.connectionTwo_mem O w hw t

theorem divergence_mem (t : ℝ) : ∀ᵐ y ∂(w).sourceMeasure,∀ l,divergence O hpositive hr d t y l∈G.lie :=
  NormalizedMetricFluxDivergence.divergence_mem d G.lie _ _
    (ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun k => ConstructedCurvatureChartCovariant.value_mem O hr w hsm hw t a k)))
    (ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun k => ConstructedCurvatureChartCovariant.covariant_mem O hpositive hr w hsm hw t a k)))

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem curvature_tensor_at {t : ℝ} (ht : t∈Ioc 0 T) : ∀ᵐ y ∂(w).sourceMeasure,∀ a k,
    C2ChartOneForm.principalPull w hw (O.node (projIcc 0 T hT.le t)).connection.curvature y a k=
      ConstructedNormalizedCurvatureFlux.curvature O d t a k y := by
  have he := ConstructedCurvatureSmoothChart.tensor_value_at O w hsm hw ht
  have hc := SmoothChartTwoFormCompatibility.tensor_ae (w).U 2 (ConstructedNormalizedCurvatureFlux.curvature O d t)
  change SmoothChartTwoFormCompatibility.tensor (w).U 2 (ConstructedNormalizedCurvatureFlux.curvature O d t)=_ at he
  rw [he] at hc
  exact hc

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem connection_eq (t : ℝ) : connection O d t=
    C2ChartOneForm.valueL w hw 2 (by norm_num) (O.node (projIcc 0 T hT.le t)).connection.two := rfl

theorem pair_tested (t : ℝ) (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (hu : tsupport φ⊆(w).U) (l : Fin 4) (v : MatrixFiber rank) :
    Integrable (NormalizedMetricFluxScalarTesting.pairIntegrand d (ConstructedNormalizedCurvatureFlux.curvature O d t)
      (CompactSingleLieOneForm.derivative φ l v hφ hc (w).sourceMeasure) (connection O d t)
      (CompactSingleLieOneForm.value φ l v hφ hc (w).sourceMeasure (⊤ : ℝ≥0∞))) (w).sourceMeasure ∧
    Integrable (fun y => φ y*inner ℝ (NormalizedMetricFluxDivergence.component d
      (ConstructedNormalizedCurvatureFlux.curvature O d t) (covariant O hpositive hr d t) l y) v) (w).sourceMeasure ∧
    NormalizedMetricFluxScalarTesting.pair d (ConstructedNormalizedCurvatureFlux.curvature O d t)
      (CompactSingleLieOneForm.derivative φ l v hφ hc (w).sourceMeasure) (connection O d t)
      (CompactSingleLieOneForm.value φ l v hφ hc (w).sourceMeasure (⊤ : ℝ≥0∞))=
      -(∫ y,φ y*inner ℝ (NormalizedMetricFluxDivergence.component d
        (ConstructedNormalizedCurvatureFlux.curvature O d t) (covariant O hpositive hr d t) l y) v ∂(w).sourceMeasure) :=
  NormalizedMetricFluxScalarTesting.pair_tested d (connection O d t)
    (ConstructedNormalizedCurvatureFlux.curvature O d t) (ConstructedNormalizedCurvatureFlux.curvatureGradient O hpositive hr d t)
    (covariant O hpositive hr d t) (NormalizedChartTransitionWindow.curvature_weakGradient d O hpositive hr t)
    (covariant_ae O hpositive hr d t) ((connection_mem O d t).mono (fun _ hy j => G.lie_skew (hy j)))
    (ConstructedCurvatureChartCovariant.value_skew O w hsm hw t) φ hφ hc hu l v

end
end YangMillsUniqueness.Geometry.ConstructedNormalizedCovariantFlux
