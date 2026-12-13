import YangMillsUniqueness.Geometry.SmoothLieBundleTest
import YangMillsUniqueness.Geometry.PrincipalLieL2TwoFormAtlas
import YangMillsUniqueness.Spatial.BoundedTestCovariantTensor

/-! The actual global covariant exterior derivative of every genuine
smooth Lie-valued test at a bare L2 Lie connection. Its local L2 values,
alternation and proper-Lie membership are derived. No spatial weak
derivative of the connection or finite-curvature premise is needed. -/

namespace YangMillsUniqueness.Geometry.PrincipalCovariantTest
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment WeakExterior HilbertCurvature ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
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

abbrev Index := CompactBundleCover.indices (rank := rank) (E := E)
abbrev Coefficient := PrincipalLieL2Atlas.space (E := E) G
abbrev Test := SmoothLieBundleTest.Test (E := E) G
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := E)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := E)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := E)

abbrev testH1 (ψ : Test (E := E) G) := SmoothLieBundleTest.h1 G d ψ
abbrev derivative (ψ : Test (E := E) G) (i : Index (rank := rank) (E := E)) :=
  CompactReferenceWeakH1.covariant (frames i) (centers i) (patches i) (CompactWeakReferenceTensor.frameDomain i)
    (BundleAtlasH1Space.localValue centers patches frames i (testH1 G d ψ).val)

def tensor (a : Coefficient (E := E) G) (ψ : Test (E := E) G) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x :=
  let D := CompactWeakReferenceTensor.tensor (testH1 G d ψ).val x
  let B := (PrincipalBundleBracket.bracket (rank := rank) (E := E) x).bilinearComp
    (PrincipalLieL2Atlas.representative G a x) (ψ.oneForm x)
  D.flip-D+B-B.flip

def localValue (a : Coefficient (E := E) G) (ψ : Test (E := E) G) (i : Index (rank := rank) (E := E)) :
    Lp (TensorFiber rank) 2 (domainMeasure (patches i).U) :=
  BoundedTestCovariantTensor.full (domainMeasure (patches i).U) (derivative G d ψ i)
    (CompactBundleL2Space.localValue i a.val) (SmoothLieBundleTest.boundedValue G ψ i)

theorem localValue_ae (a : Coefficient (E := E) G) (ψ : Test (E := E) G) (i : Index (rank := rank) (E := E)) :
    ∀ᵐ y ∂domainMeasure (patches i).U, ∀ j k : Fin 4, localValue G d a ψ i y j k=
      derivative G d ψ i y k j-derivative G d ψ i y j k+
        ⁅CompactBundleL2Space.localValue i a.val y j,SmoothLieBundleTest.boundedValue G ψ i y k⁆-
        ⁅CompactBundleL2Space.localValue i a.val y k,SmoothLieBundleTest.boundedValue G ψ i y j⁆ :=
  BoundedTestCovariantTensor.full_ae (domainMeasure (patches i).U) _ _ _

theorem tensor_coefficients (a : Coefficient (E := E) G) (ψ : Test (E := E) G) (i : Index (rank := rank) (E := E)) :
    ∀ᵐ y ∂domainMeasure (patches i).U, ∀ j k : Fin 4,
      BundleTwoTensorCoordinates.coefficients (frames i) (centers i) (tensor G d a ψ) y j k=localValue G d a ψ i y j k := by
  filter_upwards [(RiemannianPatchAE.ae_iff (patches i)).mp
      (CompactWeakReferenceTensor.local_realization (testH1 G d ψ).val i),
    PrincipalLieL2Atlas.representative_coefficients G a i,SmoothLieBundleTest.boundedValue_ae G ψ i,
    localValue_ae G d a ψ i,ae_restrict_mem (patches i).open_patch.measurableSet] with y hD ha hψ hF hy
  intro j k
  have hE := CompactBundleCover.frame_domain i hy
  simp only [BundleTwoTensorCoordinates.coefficients,BundleTwoTensorCoordinates.atPoint,tensor,
    add_apply,sub_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.bilinearComp_apply,map_add,map_sub]
  rw [PrincipalBundleBracket.coordinates G d i hE,PrincipalBundleBracket.coordinates G d i hE,hD]
  change BundleTwoTensorCoordinates.coefficients (frames i) (centers i)
      (LocalWeakReferenceTensor.representative (frames i) (patches i) (CompactWeakReferenceTensor.frameDomain i)
        (BundleAtlasH1Space.localValue centers patches frames i (testH1 G d ψ).val)) y k j-
    BundleTwoTensorCoordinates.coefficients (frames i) (centers i)
      (LocalWeakReferenceTensor.representative (frames i) (patches i) (CompactWeakReferenceTensor.frameDomain i)
        (BundleAtlasH1Space.localValue centers patches frames i (testH1 G d ψ).val)) y j k+
    ⁅BundleOneFormCoordinates.coefficients (frames i) (centers i) (PrincipalLieL2Atlas.representative G a) y j,
      BundleOneFormCoordinates.coefficients (frames i) (centers i) ψ.oneForm y k⁆-
    ⁅BundleOneFormCoordinates.coefficients (frames i) (centers i) (PrincipalLieL2Atlas.representative G a) y k,
      BundleOneFormCoordinates.coefficients (frames i) (centers i) ψ.oneForm y j⁆=_
  rw [LocalWeakReferenceTensor.coefficients_representative (frames i) (patches i)
      (CompactWeakReferenceTensor.frameDomain i) _ hy k j,
    LocalWeakReferenceTensor.coefficients_representative (frames i) (patches i)
      (CompactWeakReferenceTensor.frameDomain i) _ hy j k,ha j,ha k,hF j k,hψ]
  rfl

theorem localValue_skew (a : Coefficient (E := E) G) (ψ : Test (E := E) G) (i : Index (rank := rank) (E := E)) :
    ∀ᵐ y ∂domainMeasure (patches i).U, ∀ j k : Fin 4, localValue G d a ψ i y j k= -localValue G d a ψ i y k j := by
  filter_upwards [localValue_ae G d a ψ i] with y h
  intro j k
  rw [h j k,h k j]
  abel

theorem localValue_lie (a : Coefficient (E := E) G) (ψ : Test (E := E) G) (i : Index (rank := rank) (E := E)) :
    ∀ᵐ y ∂domainMeasure (patches i).U, ∀ j k : Fin 4, localValue G d a ψ i y j k∈G.lie := by
  filter_upwards [localValue_ae G d a ψ i,PrincipalLieH1Atlas.covariant_mem G d (testH1 G d ψ) i,
    (PrincipalLieL2Atlas.mem_iff G a.val).mp a.property i,
    (PrincipalLieH1Atlas.mem_iff G (testH1 G d ψ).val).mp (testH1 G d ψ).property i,
    SmoothLieBundleTest.h1_local_bounded_ae G d ψ i] with y hF hD ha hψ hb
  intro j k
  have hψ' (l : Fin 4) : SmoothLieBundleTest.boundedValue G ψ i y l∈G.lie := by rw [hb]; exact hψ l
  rw [hF j k]
  exact G.lie.sub_mem (G.lie.add_mem (G.lie.sub_mem (hD k j) (hD j k)) (G.bracket_mem (ha j) (hψ' k)))
    (G.bracket_mem (ha k) (hψ' j))

def atlas (a : Coefficient (E := E) G) (ψ : Test (E := E) G) :
    BundleAtlasL2TensorSpace.compactSpace (rank := rank) (E := E) :=
  BundleAtlasL2TensorReconstruction.assemble centers patches frames CompactBundleCover.frame_domain
    (tensor G d a ψ) (localValue G d a ψ) (tensor_coefficients G d a ψ)

theorem atlas_local (a : Coefficient (E := E) G) (ψ : Test (E := E) G) (i : Index (rank := rank) (E := E)) :
    BundleAtlasL2TensorSpace.localValue centers patches frames i (atlas G d a ψ)=localValue G d a ψ i := rfl

theorem atlas_skew (a : Coefficient (E := E) G) (ψ : Test (E := E) G) :
    atlas G d a ψ∈BundleAtlasL2TensorSpace.skew centers patches frames := by
  apply (BundleAtlasL2TensorSpace.mem_skew_iff centers patches frames (atlas G d a ψ)).mpr
  intro i j k
  apply Lp.ext
  have hj := BundleAtlasL2TensorSpace.entry_ae centers patches frames i j k (atlas G d a ψ)
  have hk := BundleAtlasL2TensorSpace.entry_ae centers patches frames i k j (atlas G d a ψ)
  rw [atlas_local G d a ψ i] at hj hk
  filter_upwards [hj,hk,Lp.coeFn_neg (BundleAtlasL2TensorSpace.entry centers patches frames i k j (atlas G d a ψ)),
    localValue_skew G d a ψ i] with y hj hk hn hs
  rw [hn]
  change _= -BundleAtlasL2TensorSpace.entry centers patches frames i k j (atlas G d a ψ) y
  rw [hj,hk]
  exact hs j k

def twoForm (a : Coefficient (E := E) G) (ψ : Test (E := E) G) :
    BundleAtlasL2TensorSpace.compactTwoFormSpace (rank := rank) (E := E) := ⟨atlas G d a ψ,atlas_skew G d a ψ⟩

def lieTensor (a : Coefficient (E := E) G) (ψ : Test (E := E) G) : PrincipalLieL2TwoFormAtlas.space (E := E) G :=
  ⟨twoForm G d a ψ,(PrincipalLieL2TwoFormAtlas.mem_iff G _).mpr (localValue_lie G d a ψ)⟩

theorem tensor_realization (a : Coefficient (E := E) G) (ψ : Test (E := E) G) :
    ∀ᵐ x ∂RiemannianVolume.volume,
      tensor G d a ψ x=BundleAtlasL2TensorGluing.compactGlued (lieTensor G d a ψ).val.val x :=
  BundleAtlasL2TensorReconstruction.assemble_represents centers patches frames CompactBundleCover.frame_domain
    CompactBundleCover.covers (tensor G d a ψ) (localValue G d a ψ) (tensor_coefficients G d a ψ)

theorem local_formula (a : Coefficient (E := E) G) (ψ : Test (E := E) G) (i : Index (rank := rank) (E := E)) :
    ∀ᵐ y ∂domainMeasure (patches i).U, ∀ j k : Fin 4, localValue G d a ψ i y j k=
      OneFormH1Space.derivative (patches i).U (SmoothLieBundleTest.localGraph G ψ i) y k j-
        OneFormH1Space.derivative (patches i).U (SmoothLieBundleTest.localGraph G ψ i) y j k+
        ⁅BundleFiniteCurvatureConnection.localConnection G d i a y j,SmoothLieBundleTest.boundedValue G ψ i y k⁆-
        ⁅BundleFiniteCurvatureConnection.localConnection G d i a y k,SmoothLieBundleTest.boundedValue G ψ i y j⁆ := by
  filter_upwards [localValue_ae G d a ψ i,
    PrincipalH1CurvaturePolynomial.covariant_exterior G d i (SmoothLieBundleTest.localGraph G ψ i),
    SmoothLieBundleTest.h1_local_bounded_ae G d ψ i] with y hF hD hb
  intro j k
  rw [hF j k]
  have he : derivative G d ψ i y k j-derivative G d ψ i y j k=
      OneFormH1Space.derivative (patches i).U (SmoothLieBundleTest.localGraph G ψ i) y k j-
        OneFormH1Space.derivative (patches i).U (SmoothLieBundleTest.localGraph G ψ i) y j k+
        ⁅BundleFiniteCurvatureConnection.reference G d i y j,SmoothLieBundleTest.boundedValue G ψ i y k⁆-
        ⁅BundleFiniteCurvatureConnection.reference G d i y k,SmoothLieBundleTest.boundedValue G ψ i y j⁆ := by
    rw [hb]
    exact hD j k
  rw [he]
  simp only [BundleFiniteCurvatureConnection.localConnection,PiLp.add_apply,Ring.lie_def]
  noncomm_ring


theorem continuous_localValue (ψ : Test (E := E) G) (i : Index (rank := rank) (E := E)) :
    Continuous (fun a : Coefficient (E := E) G => localValue G d a ψ i) := by
  exact continuous_const.add
    (((BoundedTestCovariantTensor.perturbation (domainMeasure (patches i).U)
      (SmoothLieBundleTest.boundedValue G ψ i)).continuous).comp
        ((CompactBundleL2Space.localValue i).continuous.comp continuous_subtype_val))

theorem continuous_lieTensor (ψ : Test (E := E) G) :
    Continuous (fun a : Coefficient (E := E) G => lieTensor G d a ψ) := by
  have h : Continuous (fun a : Coefficient (E := E) G => WithLp.toLp 2 (localValue G d a ψ)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi (continuous_localValue G d ψ))
  exact ((h.subtype_mk (fun a => (atlas G d a ψ).property)).subtype_mk
    (fun a => (twoForm G d a ψ).property)).subtype_mk (fun a => (lieTensor G d a ψ).property)

end
end YangMillsUniqueness.Geometry.PrincipalCovariantTest
