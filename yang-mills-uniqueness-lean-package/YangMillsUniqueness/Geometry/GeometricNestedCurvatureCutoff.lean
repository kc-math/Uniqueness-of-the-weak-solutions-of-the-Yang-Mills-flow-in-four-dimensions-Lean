import YangMillsUniqueness.Geometry.GeometricCommonPhysicalCurvatureCutoff

/-! A genuine larger common cutoff is one on the entire support of
 the already constructed energy cutoff. Both supports remain inside
 both actual normalized physical core images. -/
namespace YangMillsUniqueness.Geometry.GeometricNestedCurvatureCutoff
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

local notation "R" => GeometricCommonPhysicalCurvatureCutoff.radius G c i hBU u v U V d
local notation "hR" => GeometricCommonPhysicalCurvatureCutoff.radius_pos G c i hBU u v U V d
local notation "χ" => GeometricCommonPhysicalCurvatureCutoff.cutoff G c i hBU u v U V d

def outer : ContDiffBump (chartAt Domain (CompactBundleCover.centers i) q) where
  rIn := R/2
  rOut := 3*R/4
  rIn_pos := div_pos hR (by norm_num)
  rIn_lt_rOut := by linarith [hR]

theorem support_left : tsupport (outer G c i hBU u v U V d)⊆
    (GeometricNormalizedNativeComponents.window G c i hBU u U d).toWindow.image := by
  have hc : closedBall (chartAt Domain (CompactBundleCover.centers i) q)
      (GeometricPhysicalCurvatureEnergyLocal.canonicalCutoff G c i hBU u U d).rOut⊆
        (GeometricNormalizedNativeComponents.window G c i hBU u U d).toWindow.image := by
    rw [← (GeometricPhysicalCurvatureEnergyLocal.canonicalCutoff G c i hBU u U d).tsupport_eq]
    exact GeometricPhysicalCurvatureEnergyLocal.canonical_support G c i hBU u U d
  rw [(outer G c i hBU u v U V d).tsupport_eq]
  apply (closedBall_subset_closedBall (show 3*R/4≤R by linarith [hR])).trans
  exact (closedBall_subset_closedBall (min_le_left _ _)).trans hc

theorem support_right : tsupport (outer G c i hBU u v U V d)⊆
    (GeometricNormalizedNativeComponents.window G c i hBU v V d).toWindow.image := by
  have hc : closedBall (chartAt Domain (CompactBundleCover.centers i) q)
      (GeometricPhysicalCurvatureEnergyLocal.canonicalCutoff G c i hBU v V d).rOut⊆
        (GeometricNormalizedNativeComponents.window G c i hBU v V d).toWindow.image := by
    rw [← (GeometricPhysicalCurvatureEnergyLocal.canonicalCutoff G c i hBU v V d).tsupport_eq]
    exact GeometricPhysicalCurvatureEnergyLocal.canonical_support G c i hBU v V d
  rw [(outer G c i hBU u v U V d).tsupport_eq]
  apply (closedBall_subset_closedBall (show 3*R/4≤R by linarith [hR])).trans
  exact (closedBall_subset_closedBall (min_le_right _ _)).trans hc

theorem support_ball : tsupport (outer G c i hBU u v U V d)⊆ball b r :=
  (support_left G c i hBU u v U V d).trans
    (GeometricNormalizedNativeComponents.image_ball G c i hBU u U d)

theorem one_on_energy_support {x : Domain} (hx : x∈tsupport χ) : outer G c i hBU u v U V d x=1 := by
  apply (outer G c i hBU u v U V d).one_of_mem_closedBall
  rwa [(χ).tsupport_eq] at hx

theorem weighted_one (x : Domain) : χ x*outer G c i hBU u v U V d x=χ x := by
  by_cases hx : x∈tsupport χ
  · rw [one_on_energy_support G c i hBU u v U V d hx,mul_one]
  · have hz : χ x=0 := image_eq_zero_of_notMem_tsupport hx
    rw [hz,zero_mul]

end
end YangMillsUniqueness.Geometry.GeometricNestedCurvatureCutoff
