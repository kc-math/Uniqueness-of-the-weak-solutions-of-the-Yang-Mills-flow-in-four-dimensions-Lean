import YangMillsUniqueness.Geometry.ConstructedCommonHodgeWindow
import YangMillsUniqueness.Geometry.NormalizedWindowRefinement
import YangMillsUniqueness.Geometry.GeometricNestedCurvatureCutoff
import YangMillsUniqueness.Spatial.SupportedChartScalarPullback

/-! The actual physical energy cutoff and its outer cutoff fit in one
fixed common Hodge core. Its globally smooth normalized pullback is
constructed, with exact value, support and derivative bounds. The
physical energy datum is chosen BEFORE its cutoff without circularity. -/
namespace YangMillsUniqueness.Geometry.GeometricPhysicalHodgeCutoffData
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
  {q : M} (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r)
local notation "e" => ConstructedCommonHodgeWindow.inner U V d (1/64 : ℝ)
local notation "s" => NormalizedTwoFormPrincipalHodge.workingBall q

def datum : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r := NormalizedCutoffCore.window e s
local notation "d₁" => datum G c i hBU u v U V d

def energyCutoff : ContDiffBump (chartAt Domain (CompactBundleCover.centers i) q) :=
  GeometricCommonPhysicalCurvatureCutoff.cutoff G c i hBU u v U V d₁

def outerCutoff : ContDiffBump (chartAt Domain (CompactBundleCover.centers i) q) :=
  GeometricNestedCurvatureCutoff.outer G c i hBU u v U V d₁
local notation "φ" => energyCutoff G c i hBU u v U V d
local notation "η" => outerCutoff G c i hBU u v U V d

theorem native_left_image_subset :
    (GeometricNormalizedNativeComponents.window G c i hBU u U d₁).toWindow.image⊆
      (NormalizedChartTransitionWindow.window d₁).toWindow.image :=
  NormalizedWindowRefinement.nativeCore_image_subset U d₁

theorem native_right_image_subset :
    (GeometricNormalizedNativeComponents.window G c i hBU v V d₁).toWindow.image⊆
      (NormalizedChartTransitionWindow.window d₁).toWindow.image :=
  NormalizedWindowRefinement.nativeCore_image_subset V d₁

theorem energy_support_datum : tsupport φ⊆(NormalizedChartTransitionWindow.window d₁).toWindow.image :=
  (GeometricCommonPhysicalCurvatureCutoff.support_left G c i hBU u v U V d₁).trans
    (native_left_image_subset G c i hBU u v U V d)

theorem outer_support_datum : tsupport η⊆(NormalizedChartTransitionWindow.window d₁).toWindow.image :=
  (GeometricNestedCurvatureCutoff.support_left G c i hBU u v U V d₁).trans
    (native_left_image_subset G c i hBU u v U V d)

theorem energy_support_image : tsupport φ⊆(NormalizedChartTransitionWindow.window e).toWindow.image :=
  (energy_support_datum G c i hBU u v U V d).trans
    (NormalizedWindowRefinement.image_subset d₁ e (NormalizedCutoffCore.radius_lt e s).le)

theorem outer_support_image : tsupport η⊆(NormalizedChartTransitionWindow.window e).toWindow.image :=
  (outer_support_datum G c i hBU u v U V d).trans
    (NormalizedWindowRefinement.image_subset d₁ e (NormalizedCutoffCore.radius_lt e s).le)

theorem energy_inverse_support : (NormalizedChartTransitionWindow.window e).chart.symm '' tsupport φ⊆
    (NormalizedChartTransitionWindow.window d₁).U :=
  NormalizedWindowRefinement.inverse_image_subset d₁ e (energy_support_datum G c i hBU u v U V d)

theorem outer_inverse_support : (NormalizedChartTransitionWindow.window e).chart.symm '' tsupport η⊆
    (NormalizedChartTransitionWindow.window d₁).U :=
  NormalizedWindowRefinement.inverse_image_subset d₁ e (outer_support_datum G c i hBU u v U V d)

theorem weighted_outer_one (x : Domain) : φ x*η x=φ x :=
  GeometricNestedCurvatureCutoff.weighted_one G c i hBU u v U V d₁ x

def normalizedCutoff (y : Domain) : ℝ := SupportedChartScalarPullback.pullback (NormalizedChartTransitionWindow.window e)
  (φ).hasCompactSupport (energy_support_image G c i hBU u v U V d) y

theorem normalizedCutoff_eq {y : Domain} (hy : y∈(NormalizedChartTransitionWindow.window e).U) :
    normalizedCutoff G c i hBU u v U V d y=φ ((NormalizedChartTransitionWindow.window e).chart y) :=
  SupportedChartScalarPullback.pullback_eq (NormalizedChartTransitionWindow.window e) (φ).hasCompactSupport
    (energy_support_image G c i hBU u v U V d) hy

theorem normalizedCutoff_smooth : ContDiff ℝ (⊤ : ℕ∞) (normalizedCutoff G c i hBU u v U V d) :=
  SupportedChartScalarPullback.smooth (NormalizedChartTransitionWindow.window e) (φ).hasCompactSupport
    (energy_support_image G c i hBU u v U V d) (NormalizedChartTransitionWindow.window_smooth e) (φ).contDiff

theorem normalizedCutoff_compact : HasCompactSupport (normalizedCutoff G c i hBU u v U V d) :=
  SupportedChartScalarPullback.hasCompactSupport (NormalizedChartTransitionWindow.window e) (φ).hasCompactSupport
    (energy_support_image G c i hBU u v U V d)

theorem normalizedCutoff_support_datum : tsupport (normalizedCutoff G c i hBU u v U V d)⊆
    (NormalizedChartTransitionWindow.window d₁).U :=
  (SupportedChartScalarPullback.tsupport_subset (NormalizedChartTransitionWindow.window e) (φ).hasCompactSupport
    (energy_support_image G c i hBU u v U V d)).trans (energy_inverse_support G c i hBU u v U V d)

theorem normalizedCutoff_support : tsupport (normalizedCutoff G c i hBU u v U V d)⊆
    (NormalizedChartTransitionWindow.window e).U :=
  (normalizedCutoff_support_datum G c i hBU u v U V d).trans (NormalizedCutoffCore.subset e s)

theorem normalizedCutoff_metric_support : tsupport (normalizedCutoff G c i hBU u v U V d)⊆
    ball (0 : Domain) ((NormalizedTwoFormPrincipalHodge.workingBall q).radius/4) :=
  (normalizedCutoff_support_datum G c i hBU u v U V d).trans (NormalizedWindowRefinement.core_metric_subset e s)

theorem normalizedCutoff_one_region {y : Domain} (hy : y∈tsupport (normalizedCutoff G c i hBU u v U V d)) :
    NormalizedHodgeCutoff.cutoff e s y=1 :=
  NormalizedCutoffCore.one e s (normalizedCutoff_support_datum G c i hBU u v U V d hy)

theorem normalizedCutoff_norm_le_one (y : Domain) : ‖normalizedCutoff G c i hBU u v U V d y‖≤1 :=
  SupportedChartScalarPullback.norm_le_one (NormalizedChartTransitionWindow.window e) (φ).hasCompactSupport
    (energy_support_image G c i hBU u v U V d)
    (fun x => by rw [Real.norm_of_nonneg (φ).nonneg];exact (φ).le_one) y

def derivativeBound : ℝ := SupportedChartScalarPullback.derivativeBound (NormalizedChartTransitionWindow.window e)
  (φ).hasCompactSupport (energy_support_image G c i hBU u v U V d)
  (NormalizedChartTransitionWindow.window_smooth e) (φ).contDiff

theorem derivativeBound_nonneg : 0≤derivativeBound G c i hBU u v U V d :=
  SupportedChartScalarPullback.derivativeBound_nonneg (NormalizedChartTransitionWindow.window e)
    (φ).hasCompactSupport (energy_support_image G c i hBU u v U V d)
    (NormalizedChartTransitionWindow.window_smooth e) (φ).contDiff

theorem derivative_le (y : Domain) : ‖WeakCutoff.scalarGradient (normalizedCutoff G c i hBU u v U V d) y‖≤
    derivativeBound G c i hBU u v U V d :=
  SupportedChartScalarPullback.derivative_le (NormalizedChartTransitionWindow.window e)
    (φ).hasCompactSupport (energy_support_image G c i hBU u v U V d)
    (NormalizedChartTransitionWindow.window_smooth e) (φ).contDiff y

end
end YangMillsUniqueness.Geometry.GeometricPhysicalHodgeCutoffData
