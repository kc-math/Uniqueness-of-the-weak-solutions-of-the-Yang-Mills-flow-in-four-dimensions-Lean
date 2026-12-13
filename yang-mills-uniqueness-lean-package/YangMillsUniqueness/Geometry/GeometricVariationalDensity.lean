import YangMillsUniqueness.Geometry.BundleCoordinateWeakPairing
import YangMillsUniqueness.Geometry.LocalizedGeometricEquation

/-! Spatial integrability and the exact coordinate densities of the
genuine metric-volume weak pairings. The coefficient and curvature are
independent intrinsic L2 fields; no physical spatial derivative is used. -/

namespace YangMillsUniqueness.Geometry.GeometricVariationalDensity
noncomputable section
open Bundle Manifold MeasureTheory Set Function Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting LocalizedGeometricEquation
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

omit [T2Space M] in
theorem coefficient_integrable (a : Coefficient G c) (ψ : Test G c) :
    Integrable (coefficientDensity G c a ψ) RiemannianVolume.volume := by
  apply (CocycleIntrinsicL2Space.integrable G c a (testEmbedding G c ψ)).congr
  filter_upwards [testEmbedding_oneForm G c ψ] with x hψ
  simp only [CocycleIntrinsicL2Space.density,coefficientDensity]
  simp_rw [← CocycleIntrinsicLieEnergy.form_embed G c,hψ]

theorem curvature_integrable (a : Coefficient G c) (F : Curvature G c) (ψ : Test G c) :
    Integrable (curvatureDensity G c a F ψ) RiemannianVolume.volume := by
  apply (CocycleIntrinsicTwoFormL2Space.integrable G c F (CovariantTestContinuity.fromCoefficient G c a ψ)).congr
  filter_upwards [GeometricFlowEquation.fromCoefficient_tensor G c a ψ] with x hψ
  simp only [CocycleIntrinsicTwoFormL2Space.density,curvatureDensity]
  simp_rw [← CocycleIntrinsicLieEnergy.form_embed G c,hψ]

def oneCoordinateDensity (i : Index G c) (a : Coefficient G c) (ψ : Test G c) (y : Domain) : ℝ :=
  ∑ j : Fin 4, ∑ k : Fin 4, (metric (CompactBundleCover.centers i) y)⁻¹ j k*
    inner ℝ (CocycleIntrinsicL2Space.localValue G c i a y j)
      (BundleOneFormCoordinates.coefficients (CompactBundleCover.frames i) (CompactBundleCover.centers i) ψ.oneForm y k)

def curvatureCoordinateDensity (i : Index G c) (a : Coefficient G c) (F : Curvature G c)
    (ψ : Test G c) (y : Domain) : ℝ :=
  (1/2 : ℝ)*(∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, ∑ m : Fin 4,
    ((metric (CompactBundleCover.centers i) y)⁻¹ j k*(metric (CompactBundleCover.centers i) y)⁻¹ l m)*
      inner ℝ (CocycleIntrinsicTwoFormL2Space.localValue G c i F y j l)
        (PrincipalCovariantTest.localValue G (CocycleCanonicalFrames.frameData G c)
          ((CocycleIntrinsicL2Space.equivalence G c).symm a) ψ i y k m))

omit [T2Space M] in
theorem coefficient_coordinates_ae (i : Index G c) (a : Coefficient G c) (ψ : Test G c) :
    (fun y => coefficientDensity G c a ψ ((chartAt Domain (CompactBundleCover.centers i)).symm y)) =ᵐ[
      domainMeasure (CompactBundleCover.patches i).U] oneCoordinateDensity G c i a ψ := by
  filter_upwards [(RiemannianPatchAE.ae_iff (CompactBundleCover.patches i)).mp
      (ae_restrict_of_ae (CocycleLieL2Realization.oneForm_embedding G c
        ((CocycleIntrinsicL2Space.equivalence G c).symm a))),
    PrincipalLieL2Atlas.representative_coefficients G ((CocycleIntrinsicL2Space.equivalence G c).symm a) i,
    ae_restrict_mem (CompactBundleCover.patches i).open_patch.measurableSet] with y ha hc hy
  simp only [coefficientDensity,CocycleIntrinsicL2Space.oneForm,ha]
  rw [BundleCoordinateWeakPairing.one_pairing (CocycleIntrinsicL2Space.orthogonalChanges G c)
    i (CompactBundleCover.centers i) (PrincipalLieL2Atlas.representative G
      ((CocycleIntrinsicL2Space.equivalence G c).symm a)) ψ.oneForm
    ((CompactBundleCover.patches i).patch_target hy) (CompactBundleCover.frame_domain i hy)]
  simp only [oneCoordinateDensity,hc]
  rfl

theorem curvature_coordinates_ae (i : Index G c) (a : Coefficient G c) (F : Curvature G c) (ψ : Test G c) :
    (fun y => curvatureDensity G c a F ψ ((chartAt Domain (CompactBundleCover.centers i)).symm y)) =ᵐ[
      domainMeasure (CompactBundleCover.patches i).U] curvatureCoordinateDensity G c i a F ψ := by
  filter_upwards [(RiemannianPatchAE.ae_iff (CompactBundleCover.patches i)).mp
      (ae_restrict_of_ae (CocycleLieL2TwoFormRealization.twoForm_embedding G c
        ((CocycleIntrinsicTwoFormL2Space.equivalence G c).symm F))),
    PrincipalLieL2TwoFormAtlas.representative_coefficients G ((CocycleIntrinsicTwoFormL2Space.equivalence G c).symm F) i,
    PrincipalCovariantTest.tensor_coefficients G (CocycleCanonicalFrames.frameData G c)
      ((CocycleIntrinsicL2Space.equivalence G c).symm a) ψ i,
    ae_restrict_mem (CompactBundleCover.patches i).open_patch.measurableSet] with y hF hc hψ hy
  simp only [curvatureDensity,CocycleIntrinsicTwoFormL2Space.twoForm,hF]
  rw [BundleCoordinateWeakPairing.tensor_pairing (CocycleIntrinsicL2Space.orthogonalChanges G c)
    i (CompactBundleCover.centers i) (PrincipalLieL2TwoFormAtlas.representative G
      ((CocycleIntrinsicTwoFormL2Space.equivalence G c).symm F))
    (PrincipalCovariantTest.tensor G (CocycleCanonicalFrames.frameData G c)
      ((CocycleIntrinsicL2Space.equivalence G c).symm a) ψ)
    ((CompactBundleCover.patches i).patch_target hy) (CompactBundleCover.frame_domain i hy)]
  simp only [curvatureCoordinateDensity,hc,hψ]
  rfl

end
end YangMillsUniqueness.Geometry.GeometricVariationalDensity
