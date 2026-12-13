import YangMillsUniqueness.Geometry.PrincipalCovariantTest
import YangMillsUniqueness.Geometry.LocalizedSmoothLieTest

/-! Locality of the actual covariant smooth-test derivative at a bare L2
connection. If the test vanishes on an open set, its derivative tensor
vanishes there almost everywhere. Thus compactly localized tests give
legitimate localization of the actual metric-volume curvature pairing. -/

namespace YangMillsUniqueness.Geometry.CovariantTestLocality
noncomputable section
open Bundle Manifold MeasureTheory Set Function Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (G : ClosedMatrixGroup rank)
  (d : PrincipalFrameCocycle.Data G (CompactBundleCover.frames (rank := rank) (E := E)))
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := E)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := E)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := E)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem coordinates_zero_near (ψ : SmoothLieBundleTest.Test (E := E) G) (p : M)
    (e : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas e]
    {U : Set M} (hU : IsOpen U) (hψ : ∀ x∈U, ψ.oneForm x=0) {y : Domain}
    (hy : y∈(chartAt Domain p).target) (hx : (chartAt Domain p).symm y∈U) (a : Fin 4) :
    (fun z => BundleOneFormCoordinates.coefficients e p ψ.oneForm z a) =ᶠ[𝓝 y] fun _ => 0 := by
  have hn := ((chartAt Domain p).symm.continuousAt hy).preimage_mem_nhds (hU.mem_nhds hx)
  filter_upwards [hn] with z hz
  simp only [BundleOneFormCoordinates.coefficients,hψ _ hz,zero_apply,map_zero]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem coordinate_derivative_zero (ψ : SmoothLieBundleTest.Test (E := E) G) (p : M)
    (e : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas e]
    {U : Set M} (hU : IsOpen U) (hψ : ∀ x∈U, ψ.oneForm x=0) {y : Domain}
    (hy : y∈(chartAt Domain p).target) (hx : (chartAt Domain p).symm y∈U) (a : Fin 4) :
    fderiv ℝ (fun z => BundleOneFormCoordinates.coefficients e p ψ.oneForm z a) y=0 := by
  rw [(coordinates_zero_near G ψ p e hU hψ hy hx a).fderiv_eq]
  simp

theorem localValue_zero_on_open (a : PrincipalLieL2Atlas.space (E := E) G)
    (ψ : SmoothLieBundleTest.Test (E := E) G) {U : Set M} (hU : IsOpen U)
    (hψ : ∀ x∈U, ψ.oneForm x=0) (i : CompactBundleCover.indices (rank := rank) (E := E)) :
    ∀ᵐ y ∂domainMeasure (patches i).U, (chartAt Domain (centers i)).symm y∈U →
      PrincipalCovariantTest.localValue G d a ψ i y=0 := by
  filter_upwards [PrincipalCovariantTest.local_formula G d a ψ i,
    SmoothLieBundleTest.localGraph_derivative_ae G ψ i,SmoothLieBundleTest.boundedValue_ae G ψ i,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y hF hD hv hy
  intro hx
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro k
  rw [hF j k,hD,hv]
  change fderiv ℝ (fun z => BundleOneFormCoordinates.coefficients (frames i) (centers i) ψ.oneForm z k) y
      (EuclideanSpace.basisFun (Fin 4) ℝ j)-
    fderiv ℝ (fun z => BundleOneFormCoordinates.coefficients (frames i) (centers i) ψ.oneForm z j) y
      (EuclideanSpace.basisFun (Fin 4) ℝ k)+
    ⁅BundleFiniteCurvatureConnection.localConnection G d i a y j,
      BundleOneFormCoordinates.coefficients (frames i) (centers i) ψ.oneForm y k⁆-
    ⁅BundleFiniteCurvatureConnection.localConnection G d i a y k,
      BundleOneFormCoordinates.coefficients (frames i) (centers i) ψ.oneForm y j⁆=0
  rw [coordinate_derivative_zero G ψ (centers i) (frames i) hU hψ ((patches i).patch_target hy) hx k,
    coordinate_derivative_zero G ψ (centers i) (frames i) hU hψ ((patches i).patch_target hy) hx j,
    (coordinates_zero_near G ψ (centers i) (frames i) hU hψ ((patches i).patch_target hy) hx k).eq_of_nhds,
    (coordinates_zero_near G ψ (centers i) (frames i) hU hψ ((patches i).patch_target hy) hx j).eq_of_nhds]
  simp only [zero_apply,Ring.lie_def,mul_zero,zero_mul,sub_self,add_zero]

theorem tensor_zero_on_patch (a : PrincipalLieL2Atlas.space (E := E) G)
    (ψ : SmoothLieBundleTest.Test (E := E) G) {U : Set M} (hU : IsOpen U)
    (hψ : ∀ x∈U, ψ.oneForm x=0) (i : CompactBundleCover.indices (rank := rank) (E := E)) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (patches i).region,
      x∈U → PrincipalCovariantTest.tensor G d a ψ x=0 := by
  apply (RiemannianPatchAE.ae_iff (patches i)).mpr
  filter_upwards [localValue_zero_on_open G d a ψ hU hψ i,
    PrincipalCovariantTest.tensor_coefficients G d a ψ i,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y hz hc hy
  intro hx
  apply BundleTwoTensorCoordinates.coefficients_injective (frames i) (centers i)
    (PrincipalCovariantTest.tensor G d a ψ) (fun _ => 0) ((patches i).patch_target hy)
    (CompactBundleCover.frame_domain i hy)
  intro j k
  rw [hc j k,hz hx]
  simp only [PiLp.zero_apply,BundleTwoTensorCoordinates.coefficients,BundleTwoTensorCoordinates.atPoint,
    zero_apply,map_zero]

theorem tensor_zero_on_open (a : PrincipalLieL2Atlas.space (E := E) G)
    (ψ : SmoothLieBundleTest.Test (E := E) G) {U : Set M} (hU : IsOpen U)
    (hψ : ∀ x∈U, ψ.oneForm x=0) :
    ∀ᵐ x ∂RiemannianVolume.volume, x∈U → PrincipalCovariantTest.tensor G d a ψ x=0 := by
  have hc : (⋃ i : CompactBundleCover.indices (rank := rank) (E := E), (patches i).region)=univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr (CompactBundleCover.covers x)
  have h := (ae_restrict_iUnion_iff _ _).mpr (tensor_zero_on_patch G d a ψ hU hψ)
  rwa [hc,Measure.restrict_univ] at h

theorem tensor_supported_in_closed (a : PrincipalLieL2Atlas.space (E := E) G)
    (ψ : SmoothLieBundleTest.Test (E := E) G) {K : Set M} (hK : IsClosed K)
    (hψ : ∀ x∉K, ψ.oneForm x=0) :
    ∀ᵐ x ∂RiemannianVolume.volume, x∉K → PrincipalCovariantTest.tensor G d a ψ x=0 :=
  tensor_zero_on_open G d a ψ hK.isOpen_compl hψ

end
end YangMillsUniqueness.Geometry.CovariantTestLocality
