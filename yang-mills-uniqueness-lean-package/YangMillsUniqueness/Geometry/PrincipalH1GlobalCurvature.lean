import YangMillsUniqueness.Geometry.PrincipalBundleBracket
import YangMillsUniqueness.Geometry.PrincipalH1CurvaturePolynomial
import YangMillsUniqueness.Geometry.BundleAtlasL2TensorReconstruction

/-! Every genuine initial proper-Lie H1 connection has canonical global
finite L2 curvature. The globally defined reference curvature, exterior
reference derivative and bundle commutator identify the local polynomial;
actual tensor reconstruction then derives all overlap constraints.
No initial L4 or finite-curvature admission premise is added. -/

namespace YangMillsUniqueness.Geometry.PrincipalH1GlobalCurvature
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment WeakExterior HilbertCurvature ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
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

abbrev Index := CompactBundleCover.indices (rank := rank) (E := E)
abbrev Initial := PrincipalLieH1Atlas.space (E := E) G
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := E)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := E)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := E)

abbrev localH1 (i : Index (rank := rank) (E := E)) (z : Initial (E := E) G) :=
  BundleAtlasH1Space.localValue centers patches frames i z.val

def variation (z : Initial (E := E) G) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x :=
  (CompactWeakReferenceTensor.tensor z.val x).flip-CompactWeakReferenceTensor.tensor z.val x+
    (PrincipalBundleBracket.bracket (rank := rank) (E := E) x).bilinearComp
      (CompactIntrinsicEnergy.oneForm z.val x) (CompactIntrinsicEnergy.oneForm z.val x)

def tensor (z : Initial (E := E) G) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x :=
  CompactPrincipalReferenceCurvature.tensor G d x+variation G z x

include d in
theorem variation_coefficients (z : Initial (E := E) G) (i : Index (rank := rank) (E := E)) :
    ∀ᵐ y ∂domainMeasure (patches i).U, ∀ a b : Fin 4,
      BundleTwoTensorCoordinates.coefficients (frames i) (centers i) (variation G z) y a b=
        PrincipalH1CurvaturePolynomial.covariant i (localH1 G i z) y b a-
          PrincipalH1CurvaturePolynomial.covariant i (localH1 G i z) y a b+
          ⁅OneFormH1Space.value (patches i).U (localH1 G i z) y a,
            OneFormH1Space.value (patches i).U (localH1 G i z) y b⁆ := by
  have hD := CompactWeakReferenceTensor.local_realization z.val i
  have hA := BundleAtlasGluing.glued_coefficients centers patches frames CompactBundleCover.covers
    CompactBundleCover.frame_domain z.val i
  filter_upwards [(RiemannianPatchAE.ae_iff (patches i)).mp hD,hA,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y hD hA hy
  intro a b
  have hE := CompactBundleCover.frame_domain i hy
  have hA' (k : Fin 4) : BundleOneFormCoordinates.coefficients (frames i) (centers i)
      (CompactIntrinsicEnergy.oneForm z.val) y k=OneFormH1Space.value (patches i).U (localH1 G i z) y k := hA k
  simp only [BundleTwoTensorCoordinates.coefficients,BundleTwoTensorCoordinates.atPoint,variation,
    add_apply,sub_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.bilinearComp_apply,map_add,map_sub]
  rw [PrincipalBundleBracket.coordinates G d i hE,hD]
  change BundleTwoTensorCoordinates.coefficients (frames i) (centers i)
      (LocalWeakReferenceTensor.representative (frames i) (patches i) (CompactWeakReferenceTensor.frameDomain i)
        (localH1 G i z)) y b a-
    BundleTwoTensorCoordinates.coefficients (frames i) (centers i)
      (LocalWeakReferenceTensor.representative (frames i) (patches i) (CompactWeakReferenceTensor.frameDomain i)
        (localH1 G i z)) y a b+
    ⁅BundleOneFormCoordinates.coefficients (frames i) (centers i) (CompactIntrinsicEnergy.oneForm z.val) y a,
      BundleOneFormCoordinates.coefficients (frames i) (centers i) (CompactIntrinsicEnergy.oneForm z.val) y b⁆=_
  rw [LocalWeakReferenceTensor.coefficients_representative (frames i) (patches i)
      (CompactWeakReferenceTensor.frameDomain i) (localH1 G i z) hy b a,
    LocalWeakReferenceTensor.coefficients_representative (frames i) (patches i)
      (CompactWeakReferenceTensor.frameDomain i) (localH1 G i z) hy a b,hA' a,hA' b]

theorem tensor_coefficients (z : Initial (E := E) G) (i : Index (rank := rank) (E := E)) :
    ∀ᵐ y ∂domainMeasure (patches i).U, ∀ a b : Fin 4,
      BundleTwoTensorCoordinates.coefficients (frames i) (centers i) (tensor G d z) y a b=
        PrincipalH1LocalCurvature.curvature G d i z y a b := by
  filter_upwards [CompactPrincipalReferenceCurvature.tensor_coefficients G d i,
    variation_coefficients G d z i,PrincipalH1CurvaturePolynomial.local_polynomial G d i z]
      with y hR hV hF
  intro a b
  have hadd : BundleTwoTensorCoordinates.coefficients (frames i) (centers i) (tensor G d z) y a b=
      BundleTwoTensorCoordinates.coefficients (frames i) (centers i)
          (CompactPrincipalReferenceCurvature.tensor G d) y a b+
        BundleTwoTensorCoordinates.coefficients (frames i) (centers i) (variation G z) y a b := by
    simp only [BundleTwoTensorCoordinates.coefficients,BundleTwoTensorCoordinates.atPoint,tensor,
      add_apply,map_add]
  rw [hadd,hR a b,hV a b,hF a b]
  abel

def atlas (z : Initial (E := E) G) : BundleAtlasL2TensorSpace.compactSpace (rank := rank) (E := E) :=
  BundleAtlasL2TensorReconstruction.assemble centers patches frames CompactBundleCover.frame_domain
    (tensor G d z) (fun i => PrincipalH1LocalCurvature.curvature G d i z) (tensor_coefficients G d z)

theorem atlas_local (z : Initial (E := E) G) (i : Index (rank := rank) (E := E)) :
    BundleAtlasL2TensorSpace.localValue centers patches frames i (atlas G d z)=
      PrincipalH1LocalCurvature.curvature G d i z := rfl

theorem atlas_skew (z : Initial (E := E) G) :
    atlas G d z∈BundleAtlasL2TensorSpace.skew centers patches frames := by
  apply (BundleAtlasL2TensorSpace.mem_skew_iff centers patches frames (atlas G d z)).mpr
  intro i a b
  apply Lp.ext
  have ha := BundleAtlasL2TensorSpace.entry_ae centers patches frames i a b (atlas G d z)
  have hb := BundleAtlasL2TensorSpace.entry_ae centers patches frames i b a (atlas G d z)
  rw [atlas_local G d z i] at ha hb
  filter_upwards [ha,hb,Lp.coeFn_neg (BundleAtlasL2TensorSpace.entry centers patches frames i b a (atlas G d z)),
    PrincipalH1LocalCurvature.curvature_skew G d i z] with y ha hb hn hs
  rw [hn]
  change _= -BundleAtlasL2TensorSpace.entry centers patches frames i b a (atlas G d z) y
  rw [ha,hb]
  exact hs a b

def curvature (z : Initial (E := E) G) : BundleFiniteCurvatureConnection.Curvature (rank := rank) (E := E) :=
  ⟨atlas G d z,atlas_skew G d z⟩

theorem weak_curvature (z : Initial (E := E) G) :
    BundleFiniteCurvatureConnection.Satisfies G d (PrincipalLieL2Atlas.h1Coefficient G z) (curvature G d z) :=
  fun i => PrincipalH1LocalCurvature.weak_curvature G d i z

def initialGraph (z : Initial (E := E) G) : BundleFiniteCurvatureConnection.Graph G d :=
  ⟨(PrincipalLieL2Atlas.h1Coefficient G z,curvature G d z),weak_curvature G d z⟩

theorem initialGraph_coefficient (z : Initial (E := E) G) :
    BundleFiniteCurvatureConnection.coefficient G d (initialGraph G d z)=PrincipalLieL2Atlas.h1Coefficient G z := rfl

theorem initialGraph_injective : Function.Injective (initialGraph G d) := by
  intro z w h
  apply PrincipalLieL2Atlas.h1Coefficient_injective G
  exact congrArg (BundleFiniteCurvatureConnection.coefficient G d) h

theorem initialGraph_zero : initialGraph G d (0 : Initial (E := E) G)=
    CompactPrincipalReferenceCurvature.referenceGraph G d := by
  apply BundleFiniteCurvatureConnection.coefficient_injective G d
  exact map_zero _

theorem admissible (z : Initial (E := E) G) :
    BundleFiniteCurvatureConnection.Admissible G d (PrincipalLieL2Atlas.h1Coefficient G z) :=
  ⟨curvature G d z,weak_curvature G d z⟩

theorem tensor_realization (z : Initial (E := E) G) :
    ∀ᵐ x ∂RiemannianVolume.volume, tensor G d z x=BundleAtlasL2TensorGluing.compactGlued (curvature G d z).val x :=
  BundleAtlasL2TensorReconstruction.assemble_represents centers patches frames CompactBundleCover.frame_domain
    CompactBundleCover.covers (tensor G d z) (fun i => PrincipalH1LocalCurvature.curvature G d i z)
    (tensor_coefficients G d z)

end
end YangMillsUniqueness.Geometry.PrincipalH1GlobalCurvature
