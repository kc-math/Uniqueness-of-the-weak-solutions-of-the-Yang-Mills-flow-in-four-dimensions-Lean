import YangMillsUniqueness.Geometry.CocycleIntrinsicL2Space
import YangMillsUniqueness.Geometry.CocycleIntrinsicTwoFormL2Space

/-! The actual admitted finite-curvature connections have coefficient
and curvature in the intrinsic adjoint Lie-bundle Hilbert spaces. Their
curvature is exactly the same canonical global weak curvature, including
the standard one-half two-form contraction. This constructs no curvature
for inadmissible L2 data and does not assume physical spatial H1. -/

namespace YangMillsUniqueness.Geometry.CocycleFiniteCurvatureHilbert
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment WeakExterior ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

abbrev Connection := BundleFiniteCurvatureConnection.Graph G (CocycleCanonicalFrames.frameData G c)
abbrev Coefficient := CocycleIntrinsicL2Space.Space G c
abbrev Curvature := CocycleIntrinsicTwoFormL2Space.Space G c
abbrev Index := CocycleIntrinsicL2Space.Index G c

def coefficient (A : Connection G c) : Coefficient G c :=
  CocycleIntrinsicL2Space.equivalence G c
    (BundleFiniteCurvatureConnection.coefficient G (CocycleCanonicalFrames.frameData G c) A)

def curvature (A : Connection G c) : Curvature G c :=
  CocycleIntrinsicTwoFormL2Space.equivalence G c
    ⟨BundleFiniteCurvatureConnection.curvature G (CocycleCanonicalFrames.frameData G c) A,
      PrincipalLieL2TwoFormAtlas.curvature_mem G (CocycleCanonicalFrames.frameData G c)
        (BundleFiniteCurvatureConnection.coefficient G (CocycleCanonicalFrames.frameData G c) A)
        (BundleFiniteCurvatureConnection.curvature G (CocycleCanonicalFrames.frameData G c) A) A.property⟩

theorem coefficient_injective : Function.Injective (coefficient G c) := by
  intro A B h
  apply BundleFiniteCurvatureConnection.coefficient_injective G (CocycleCanonicalFrames.frameData G c)
  exact (CocycleIntrinsicL2Space.equivalence G c).injective h

theorem local_coefficient (A : Connection G c) (i : Index G c) :
    CocycleIntrinsicL2Space.localValue G c i (coefficient G c A)=
      CompactBundleL2Space.localValue i
        (BundleFiniteCurvatureConnection.coefficient G (CocycleCanonicalFrames.frameData G c) A).val := rfl

theorem local_curvature (A : Connection G c) (i : Index G c) :
    CocycleIntrinsicTwoFormL2Space.localValue G c i (curvature G c A)=
      BundleFiniteCurvatureConnection.localCurvature i
        (BundleFiniteCurvatureConnection.curvature G (CocycleCanonicalFrames.frameData G c) A) := rfl

theorem weak_curvature (A : Connection G c) (i : Index G c) :
    WeakCurvature (CompactBundleCover.patches i).U
      (BundleFiniteCurvatureConnection.localConnection G (CocycleCanonicalFrames.frameData G c) i
        (BundleFiniteCurvatureConnection.coefficient G (CocycleCanonicalFrames.frameData G c) A))
      (CocycleIntrinsicTwoFormL2Space.localValue G c i (curvature G c A)) :=
  A.property i

theorem curvature_twoForm (A : Connection G c) :
    CocycleIntrinsicTwoFormL2Space.twoForm G c (curvature G c A)=
      BundleFiniteCurvatureLie.associatedTensor G c A := rfl

theorem curvature_embedding (A : Connection G c) :
    ∀ᵐ x ∂RiemannianVolume.volume, ∀ v w : TangentSpace I x,
      CocycleAdjointBundles.embed G c x
        (CocycleIntrinsicTwoFormL2Space.twoForm G c (curvature G c A) x v w)=
      BundleFiniteCurvatureLie.tensor G (CocycleCanonicalFrames.frameData G c) A x v w :=
  BundleFiniteCurvatureLie.associatedTensor_embedding G c A

theorem curvature_norm_sq (A : Connection G c) :
    ‖curvature G c A‖^2=∫ x, (1/2 : ℝ)*(∑ a : Fin 4, ∑ b : Fin 4,
      ‖BundleFiniteCurvatureLie.associatedTensor G c A x (orthonormalFrame x a) (orthonormalFrame x b)‖^2)
      ∂RiemannianVolume.volume :=
  CocycleIntrinsicTwoFormL2Space.norm_sq_eq_integral G c (curvature G c A)

theorem curvature_ae_unique (A : Connection G c) (F : Curvature G c)
    (hF : ∀ i : Index G c, WeakCurvature (CompactBundleCover.patches i).U
      (BundleFiniteCurvatureConnection.localConnection G (CocycleCanonicalFrames.frameData G c) i
        (BundleFiniteCurvatureConnection.coefficient G (CocycleCanonicalFrames.frameData G c) A))
      (CocycleIntrinsicTwoFormL2Space.localValue G c i F)) : curvature G c A=F := by
  apply (CocycleIntrinsicTwoFormL2Space.equivalence G c).symm.injective
  apply Subtype.ext
  exact BundleFiniteCurvatureConnection.curvature_unique G (CocycleCanonicalFrames.frameData G c)
    (BundleFiniteCurvatureConnection.coefficient G (CocycleCanonicalFrames.frameData G c) A)
    (BundleFiniteCurvatureConnection.curvature G (CocycleCanonicalFrames.frameData G c) A)
    ((CocycleIntrinsicTwoFormL2Space.equivalence G c).symm F).val A.property hF

end
end YangMillsUniqueness.Geometry.CocycleFiniteCurvatureHilbert
