import YangMillsUniqueness.Geometry.CompactChartIntegral
import YangMillsUniqueness.Geometry.GeometricVariationalDensity

/-! The exact local coordinate form of the actual weak equation, including
the genuine volume density, inverse metric and half-ordered two-form
pairing. All spatial integrability is derived for the same L2 fields. -/

namespace YangMillsUniqueness.Geometry.MetricCoordinateWeakEquation
noncomputable section
open Bundle Manifold MeasureTheory Set Function Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting GeometricFlowEquation
open LocalizedGeometricEquation GeometricVariationalDensity
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

theorem coefficient_coordinate_integrable (i : Index G c) {K : Set Domain} (hK : IsCompact K)
    (hKU : K⊆(CompactBundleCover.patches i).U) (a : Coefficient G c) (ψ : Test G c) :
    IntegrableOn (fun y => RiemannianChartVolume.density (CompactBundleCover.centers i) y*
      oneCoordinateDensity G c i a ψ y) K := by
  have htarget : K⊆(chartAt Domain (CompactBundleCover.centers i)).target := fun _ hy =>
    (CompactBundleCover.patches i).patch_target (hKU hy)
  apply (CompactChartIntegral.integrable_on_compact (CompactBundleCover.centers i) hK htarget
    (coefficient_integrable G c a ψ).integrableOn).congr
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hKU (coefficient_coordinates_ae G c i a ψ)] with y hy
  exact congrArg (fun z => RiemannianChartVolume.density (CompactBundleCover.centers i) y*z) hy

theorem curvature_coordinate_integrable (i : Index G c) {K : Set Domain} (hK : IsCompact K)
    (hKU : K⊆(CompactBundleCover.patches i).U) (a : Coefficient G c) (F : Curvature G c) (ψ : Test G c) :
    IntegrableOn (fun y => RiemannianChartVolume.density (CompactBundleCover.centers i) y*
      curvatureCoordinateDensity G c i a F ψ y) K := by
  have htarget : K⊆(chartAt Domain (CompactBundleCover.centers i)).target := fun _ hy =>
    (CompactBundleCover.patches i).patch_target (hKU hy)
  apply (CompactChartIntegral.integrable_on_compact (CompactBundleCover.centers i) hK htarget
    (curvature_integrable G c a F ψ).integrableOn).congr
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hKU (curvature_coordinates_ae G c i a F ψ)] with y hy
  exact congrArg (fun z => RiemannianChartVolume.density (CompactBundleCover.centers i) y*z) hy

theorem testPair_coordinates (i : Index G c) {K : Set Domain} (hK : IsCompact K)
    (hKU : K⊆(CompactBundleCover.patches i).U) (a : Coefficient G c) (ψ : Test G c)
    (hψ : ∀ x∉(chartAt Domain (CompactBundleCover.centers i)).symm '' K, ψ.oneForm x=0) :
    testPair G c a ψ=∫ y in K, RiemannianChartVolume.density (CompactBundleCover.centers i) y*
      oneCoordinateDensity G c i a ψ y := by
  have htarget : K⊆(chartAt Domain (CompactBundleCover.centers i)).target := fun _ hy =>
    (CompactBundleCover.patches i).patch_target (hKU hy)
  have hclosed : IsClosed ((chartAt Domain (CompactBundleCover.centers i)).symm '' K) :=
    (hK.image_of_continuousOn ((chartAt Domain (CompactBundleCover.centers i)).symm.continuousOn.mono htarget)).isClosed
  rw [testPair_restrict G c a ψ hclosed hψ,CompactChartIntegral.integral_on_compact
    (CompactBundleCover.centers i) hK htarget (coefficient_integrable G c a ψ).integrableOn]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hKU (coefficient_coordinates_ae G c i a ψ)] with y hy
  exact congrArg (fun z => RiemannianChartVolume.density (CompactBundleCover.centers i) y*z) hy

theorem curvaturePair_coordinates (i : Index G c) {K : Set Domain} (hK : IsCompact K)
    (hKU : K⊆(CompactBundleCover.patches i).U) (a : Coefficient G c) (F : Curvature G c) (ψ : Test G c)
    (hψ : ∀ x∉(chartAt Domain (CompactBundleCover.centers i)).symm '' K, ψ.oneForm x=0) :
    curvaturePair G c a F ψ=∫ y in K, RiemannianChartVolume.density (CompactBundleCover.centers i) y*
      curvatureCoordinateDensity G c i a F ψ y := by
  have htarget : K⊆(chartAt Domain (CompactBundleCover.centers i)).target := fun _ hy =>
    (CompactBundleCover.patches i).patch_target (hKU hy)
  have hclosed : IsClosed ((chartAt Domain (CompactBundleCover.centers i)).symm '' K) :=
    (hK.image_of_continuousOn ((chartAt Domain (CompactBundleCover.centers i)).symm.continuousOn.mono htarget)).isClosed
  rw [curvaturePair_restrict G c a F ψ hclosed hψ,CompactChartIntegral.integral_on_compact
    (CompactBundleCover.centers i) hK htarget (curvature_integrable G c a F ψ).integrableOn]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hKU (curvature_coordinates_ae G c i a F ψ)] with y hy
  exact congrArg (fun z => RiemannianChartVolume.density (CompactBundleCover.centers i) y*z) hy

theorem coefficient_integral_continuousOn {X : Type*} [TopologicalSpace X]
    (i : Index G c) {K : Set Domain} (hK : IsCompact K) (hKU : K⊆(CompactBundleCover.patches i).U)
    (ψ : Test G c) (hψ : ∀ x∉(chartAt Domain (CompactBundleCover.centers i)).symm '' K, ψ.oneForm x=0)
    {a : X → Coefficient G c} {s : Set X} (ha : ContinuousOn a s) :
    ContinuousOn (fun t => ∫ y in K, RiemannianChartVolume.density (CompactBundleCover.centers i) y*
      oneCoordinateDensity G c i (a t) ψ y) s := by
  apply (ha.inner (continuousOn_const (c := testEmbedding G c ψ))).congr
  intro t _
  exact (testPair_coordinates G c i hK hKU (a t) ψ hψ).symm.trans (testPair_eq_inner G c (a t) ψ)

theorem curvature_integral_continuousOn {X : Type*} [TopologicalSpace X]
    (i : Index G c) {K : Set Domain} (hK : IsCompact K) (hKU : K⊆(CompactBundleCover.patches i).U)
    (ψ : Test G c) (hψ : ∀ x∉(chartAt Domain (CompactBundleCover.centers i)).symm '' K, ψ.oneForm x=0)
    {a : X → Coefficient G c} {F : X → Curvature G c} {s : Set X}
    (ha : ContinuousOn a s) (hF : ContinuousOn F s) :
    ContinuousOn (fun t => ∫ y in K, RiemannianChartVolume.density (CompactBundleCover.centers i) y*
      curvatureCoordinateDensity G c i (a t) (F t) ψ y) s := by
  have hc : ContinuousOn (fun t => inner ℝ (F t) (CovariantTestContinuity.fromCoefficient G c (a t) ψ)) s :=
    hF.inner ((CovariantTestContinuity.continuous_fromCoefficient G c ψ).comp_continuousOn ha)
  apply hc.congr
  intro t _
  exact (curvaturePair_coordinates G c i hK hKU (a t) (F t) ψ hψ).symm.trans
    (curvaturePair_eq_inner G c (a t) (F t) ψ)

theorem coordinate_equation_integrable {a : ℝ → Coefficient G c} {F : ℝ → Curvature G c} {T : ℝ}
    (ha : ContinuousOn a (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T))
    (i : Index G c) {K : Set Domain} (hK : IsCompact K) (hKU : K⊆(CompactBundleCover.patches i).U)
    (ψ : Test G c) (hψ : ∀ x∉(chartAt Domain (CompactBundleCover.centers i)).symm '' K, ψ.oneForm x=0)
    (θ : ℝ → ℝ) (hθ : Model.IsTimeTest T θ) :
    IntegrableOn (fun t =>
      (∫ y in K, RiemannianChartVolume.density (CompactBundleCover.centers i) y*
        oneCoordinateDensity G c i (a t) ψ y)*deriv θ t-
      (∫ y in K, RiemannianChartVolume.density (CompactBundleCover.centers i) y*
        curvatureCoordinateDensity G c i (a t) (F t) ψ y)*θ t) (Icc 0 T) := by
  have hderiv : Continuous (deriv θ) := (hθ.1.of_le (by simp) : ContDiff ℝ 1 θ).continuous_deriv_one
  exact (((coefficient_integral_continuousOn G c i hK hKU ψ hψ ha).mul hderiv.continuousOn).sub
    ((curvature_integral_continuousOn G c i hK hKU ψ hψ ha hF).mul
      hθ.1.continuous.continuousOn)).integrableOn_compact isCompact_Icc

theorem distributional_coordinates {a : ℝ → Coefficient G c} {F : ℝ → Curvature G c} {T : ℝ}
    (hPDE : DistributionalFlow G c a F T) (i : Index G c) {K : Set Domain} (hK : IsCompact K)
    (hKU : K⊆(CompactBundleCover.patches i).U) (ψ : Test G c)
    (hψ : ∀ x∉(chartAt Domain (CompactBundleCover.centers i)).symm '' K, ψ.oneForm x=0)
    (θ : ℝ → ℝ) (hθ : Model.IsTimeTest T θ) :
    (∫ t in Icc 0 T,
      (∫ y in K, RiemannianChartVolume.density (CompactBundleCover.centers i) y*
        oneCoordinateDensity G c i (a t) ψ y)*deriv θ t-
      (∫ y in K, RiemannianChartVolume.density (CompactBundleCover.centers i) y*
        curvatureCoordinateDensity G c i (a t) (F t) ψ y)*θ t)=0 := by
  have h := hPDE ψ θ hθ
  simpa only [testPair_coordinates G c i hK hKU _ ψ hψ,
    curvaturePair_coordinates G c i hK hKU _ _ ψ hψ] using h

end
end YangMillsUniqueness.Geometry.MetricCoordinateWeakEquation
