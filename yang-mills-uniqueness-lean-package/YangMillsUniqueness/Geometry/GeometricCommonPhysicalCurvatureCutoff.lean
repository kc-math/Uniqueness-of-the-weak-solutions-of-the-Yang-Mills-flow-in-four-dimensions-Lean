import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureEnergyLocal

/-! A genuine common nonzero physical cutoff for two actual constructed
flows. Its support is inside BOTH of their actual normalized core images;
no identification of their separately chosen core radii is assumed. -/
namespace YangMillsUniqueness.Geometry.GeometricCommonPhysicalCurvatureCutoff
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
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
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (U : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
  (V : GeometricBallTemporalCoulomb.Output G c i hBU v hT P₀)

variable {q : M} (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r)

def radius : ℝ := min (GeometricPhysicalCurvatureEnergyLocal.canonicalCutoff G c i hBU u U d).rOut
  (GeometricPhysicalCurvatureEnergyLocal.canonicalCutoff G c i hBU v V d).rOut

theorem radius_pos : 0<radius G c i hBU u v U V d :=
  lt_min (GeometricPhysicalCurvatureEnergyLocal.canonicalCutoff G c i hBU u U d).rOut_pos
    (GeometricPhysicalCurvatureEnergyLocal.canonicalCutoff G c i hBU v V d).rOut_pos

def cutoff : ContDiffBump (chartAt Domain (CompactBundleCover.centers i) q) :=
  BumpScalarProductData.cutoff _ (radius_pos G c i hBU u v U V d)

theorem support_left : tsupport (cutoff G c i hBU u v U V d)⊆
    (GeometricNormalizedNativeComponents.window G c i hBU u U d).toWindow.image := by
  have hc : closedBall (chartAt Domain (CompactBundleCover.centers i) q)
      (GeometricPhysicalCurvatureEnergyLocal.canonicalCutoff G c i hBU u U d).rOut⊆
        (GeometricNormalizedNativeComponents.window G c i hBU u U d).toWindow.image := by
    rw [← (GeometricPhysicalCurvatureEnergyLocal.canonicalCutoff G c i hBU u U d).tsupport_eq]
    exact GeometricPhysicalCurvatureEnergyLocal.canonical_support G c i hBU u U d
  exact (BumpScalarProductData.support_inside _ (radius_pos G c i hBU u v U V d)).trans
    (ball_subset_closedBall.trans ((closedBall_subset_closedBall (min_le_left _ _)).trans hc))

theorem support_right : tsupport (cutoff G c i hBU u v U V d)⊆
    (GeometricNormalizedNativeComponents.window G c i hBU v V d).toWindow.image := by
  have hc : closedBall (chartAt Domain (CompactBundleCover.centers i) q)
      (GeometricPhysicalCurvatureEnergyLocal.canonicalCutoff G c i hBU v V d).rOut⊆
        (GeometricNormalizedNativeComponents.window G c i hBU v V d).toWindow.image := by
    rw [← (GeometricPhysicalCurvatureEnergyLocal.canonicalCutoff G c i hBU v V d).tsupport_eq]
    exact GeometricPhysicalCurvatureEnergyLocal.canonical_support G c i hBU v V d
  exact (BumpScalarProductData.support_inside _ (radius_pos G c i hBU u v U V d)).trans
    (ball_subset_closedBall.trans ((closedBall_subset_closedBall (min_le_right _ _)).trans hc))

theorem support_ball : tsupport (cutoff G c i hBU u v U V d)⊆ball b r :=
  (support_left G c i hBU u v U V d).trans
    (GeometricNormalizedNativeComponents.image_ball G c i hBU u U d)

theorem one_on_core {x : Domain}
    (hx : x∈closedBall (chartAt Domain (CompactBundleCover.centers i) q) (radius G c i hBU u v U V d/4)) :
    cutoff G c i hBU u v U V d x=1 := BumpScalarProductData.one _ (radius_pos G c i hBU u v U V d) hx

theorem one : cutoff G c i hBU u v U V d (chartAt Domain (CompactBundleCover.centers i) q)=1 :=
  one_on_core G c i hBU u v U V d (mem_closedBall_self (div_nonneg (radius_pos G c i hBU u v U V d).le (by norm_num)))

end
end YangMillsUniqueness.Geometry.GeometricCommonPhysicalCurvatureCutoff
