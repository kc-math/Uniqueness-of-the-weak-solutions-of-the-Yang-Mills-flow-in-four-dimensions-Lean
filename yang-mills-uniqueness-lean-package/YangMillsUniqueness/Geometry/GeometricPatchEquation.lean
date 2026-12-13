import YangMillsUniqueness.Geometry.MetricPatchGlobalIntegral
import YangMillsUniqueness.Geometry.GeometricVariationalDensity

/-! Genuine global smooth bundle tests supported inside a chart patch
give the exact whole-patch coordinate equation. Support of the covariant
test tensor is derived by locality at bare L2 physical coefficients. -/

namespace YangMillsUniqueness.Geometry.GeometricPatchEquation
noncomputable section
open Bundle Manifold MeasureTheory Set Function Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting GeometricFlowEquation
open LocalizedGeometricEquation GeometricVariationalDensity
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

omit [T2Space M] in
theorem coefficient_coordinate_integrable (i : Index G c) (a : Coefficient G c) (ψ : Test G c) :
    Integrable (fun y => RiemannianChartVolume.density (CompactBundleCover.centers i) y*
      oneCoordinateDensity G c i a ψ y) (domainMeasure (CompactBundleCover.patches i).U) := by
  apply (MetricPatchGlobalIntegral.integrable_on_patch (CompactBundleCover.patches i)
    (coefficient_integrable G c a ψ).integrableOn).congr
  filter_upwards [coefficient_coordinates_ae G c i a ψ] with y hy
  exact congrArg (fun z => RiemannianChartVolume.density (CompactBundleCover.centers i) y*z) hy

theorem curvature_coordinate_integrable (i : Index G c) (a : Coefficient G c) (F : Curvature G c) (ψ : Test G c) :
    Integrable (fun y => RiemannianChartVolume.density (CompactBundleCover.centers i) y*
      curvatureCoordinateDensity G c i a F ψ y) (domainMeasure (CompactBundleCover.patches i).U) := by
  apply (MetricPatchGlobalIntegral.integrable_on_patch (CompactBundleCover.patches i)
    (curvature_integrable G c a F ψ).integrableOn).congr
  filter_upwards [curvature_coordinates_ae G c i a F ψ] with y hy
  exact congrArg (fun z => RiemannianChartVolume.density (CompactBundleCover.centers i) y*z) hy

omit [T2Space M] in
theorem testPair_patch (i : Index G c) {K : Set Domain}
    (hKU : K ⊆ (CompactBundleCover.patches i).U) (a : Coefficient G c) (ψ : Test G c)
    (hψ : ∀ x ∉ (chartAt Domain (CompactBundleCover.centers i)).symm '' K, ψ.oneForm x = 0) :
    testPair G c a ψ = ∫ y, RiemannianChartVolume.density (CompactBundleCover.centers i) y*
      oneCoordinateDensity G c i a ψ y ∂domainMeasure (CompactBundleCover.patches i).U := by
  have hz : ∀ x ∉ (CompactBundleCover.patches i).region, coefficientDensity G c a ψ x = 0 := by
    intro x hx
    have hxK : x ∉ (chartAt Domain (CompactBundleCover.centers i)).symm '' K :=
      fun h => hx ((image_mono hKU) h)
    simp only [coefficientDensity,hψ x hxK,zero_apply,map_zero,Finset.sum_const_zero]
  have hr : testPair G c a ψ = ∫ x in (CompactBundleCover.patches i).region,
      coefficientDensity G c a ψ x ∂RiemannianVolume.volume :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
  rw [hr,MetricPatchGlobalIntegral.integral_on_patch (CompactBundleCover.patches i)
    (coefficient_integrable G c a ψ).integrableOn]
  apply integral_congr_ae
  filter_upwards [coefficient_coordinates_ae G c i a ψ] with y hy
  exact congrArg (fun z => RiemannianChartVolume.density (CompactBundleCover.centers i) y*z) hy

theorem curvaturePair_patch (i : Index G c) {K : Set Domain} (hK : IsCompact K)
    (hKU : K ⊆ (CompactBundleCover.patches i).U) (a : Coefficient G c) (F : Curvature G c) (ψ : Test G c)
    (hψ : ∀ x ∉ (chartAt Domain (CompactBundleCover.centers i)).symm '' K, ψ.oneForm x = 0) :
    curvaturePair G c a F ψ = ∫ y, RiemannianChartVolume.density (CompactBundleCover.centers i) y*
      curvatureCoordinateDensity G c i a F ψ y ∂domainMeasure (CompactBundleCover.patches i).U := by
  have hclosed : IsClosed ((chartAt Domain (CompactBundleCover.centers i)).symm '' K) :=
    (hK.image_of_continuousOn ((chartAt Domain (CompactBundleCover.centers i)).symm.continuousOn.mono
      (hKU.trans (CompactBundleCover.patches i).patch_target))).isClosed
  have hz := CovariantTestLocality.tensor_supported_in_closed G (CocycleCanonicalFrames.frameData G c)
    ((CocycleIntrinsicL2Space.equivalence G c).symm a) ψ hclosed hψ
  have hzero : ∀ᵐ x ∂RiemannianVolume.volume, x ∉ (CompactBundleCover.patches i).region →
      curvatureDensity G c a F ψ x = 0 := by
    filter_upwards [hz] with x hx
    intro hxU
    have hxK : x ∉ (chartAt Domain (CompactBundleCover.centers i)).symm '' K :=
      fun h => hxU ((image_mono hKU) h)
    simp only [curvatureDensity,hx hxK,zero_apply,map_zero,Finset.sum_const_zero,mul_zero]
  have hr : curvaturePair G c a F ψ = ∫ x in (CompactBundleCover.patches i).region,
      curvatureDensity G c a F ψ x ∂RiemannianVolume.volume :=
    (setIntegral_eq_integral_of_ae_compl_eq_zero hzero).symm
  rw [hr,MetricPatchGlobalIntegral.integral_on_patch (CompactBundleCover.patches i)
    (curvature_integrable G c a F ψ).integrableOn]
  apply integral_congr_ae
  filter_upwards [curvature_coordinates_ae G c i a F ψ] with y hy
  exact congrArg (fun z => RiemannianChartVolume.density (CompactBundleCover.centers i) y*z) hy

theorem distributional_patch {a : ℝ → Coefficient G c} {F : ℝ → Curvature G c} {T : ℝ}
    (hPDE : DistributionalFlow G c a F T) (i : Index G c) {K : Set Domain} (hK : IsCompact K)
    (hKU : K ⊆ (CompactBundleCover.patches i).U) (ψ : Test G c)
    (hψ : ∀ x ∉ (chartAt Domain (CompactBundleCover.centers i)).symm '' K, ψ.oneForm x = 0)
    (θ : ℝ → ℝ) (hθ : Model.IsTimeTest T θ) :
    (∫ t in Icc 0 T,
      (∫ y, RiemannianChartVolume.density (CompactBundleCover.centers i) y*
        oneCoordinateDensity G c i (a t) ψ y ∂domainMeasure (CompactBundleCover.patches i).U)*deriv θ t-
      (∫ y, RiemannianChartVolume.density (CompactBundleCover.centers i) y*
        curvatureCoordinateDensity G c i (a t) (F t) ψ y ∂domainMeasure (CompactBundleCover.patches i).U)*θ t) = 0 := by
  have hp := hPDE ψ θ hθ
  simpa only [testPair_patch G c i hKU _ ψ hψ,curvaturePair_patch G c i hK hKU _ _ ψ hψ] using hp

end
end YangMillsUniqueness.Geometry.GeometricPatchEquation
