import YangMillsUniqueness.Geometry.PrincipalH1GlobalCurvature
import YangMillsUniqueness.Geometry.CocycleFiniteCurvatureHilbert

/-! Every actual H1 initial adjoint Lie-bundle connection is realized in
the admitted global connection class. Its coefficient is the existing
intrinsic H1 inclusion, and its curvature is the same reference/exterior/
commutator tensor in the intrinsic complete two-form Hilbert space. -/

namespace YangMillsUniqueness.Geometry.CocycleH1InitialRealization
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment WeakExterior ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

abbrev Initial := CocycleWeakLieRealization.Space G c
abbrev Connection := CocycleFiniteCurvatureHilbert.Connection G c

def initialEmbedding : Initial G c → Connection G c :=
  PrincipalH1GlobalCurvature.initialGraph G (CocycleCanonicalFrames.frameData G c)

theorem initialEmbedding_injective : Function.Injective (initialEmbedding G c) :=
  PrincipalH1GlobalCurvature.initialGraph_injective G (CocycleCanonicalFrames.frameData G c)

theorem coefficient_embedding (z : Initial G c) :
    CocycleFiniteCurvatureHilbert.coefficient G c (initialEmbedding G c z)=CocycleIntrinsicL2Space.h1Coefficient G c z := rfl

theorem initial_oneForm (z : Initial G c) :
    CocycleIntrinsicL2Space.oneForm G c
      (CocycleFiniteCurvatureHilbert.coefficient G c (initialEmbedding G c z))=
      CocycleWeakLieRealization.oneForm G c z := rfl

theorem initial_weak_curvature (z : Initial G c) (i : CocycleFiniteCurvatureHilbert.Index G c) :
    WeakCurvature (CompactBundleCover.patches i).U
      (BundleFiniteCurvatureConnection.localConnection G (CocycleCanonicalFrames.frameData G c) i
        (PrincipalLieL2Atlas.h1Coefficient G z))
      (CocycleIntrinsicTwoFormL2Space.localValue G c i
        (CocycleFiniteCurvatureHilbert.curvature G c (initialEmbedding G c z))) :=
  CocycleFiniteCurvatureHilbert.weak_curvature G c (initialEmbedding G c z) i

theorem initial_curvature_tensor (z : Initial G c) :
    ∀ᵐ x ∂RiemannianVolume.volume, ∀ v w : TangentSpace I x,
      CocycleAdjointBundles.embed G c x
        (CocycleIntrinsicTwoFormL2Space.twoForm G c
          (CocycleFiniteCurvatureHilbert.curvature G c (initialEmbedding G c z)) x v w)=
      PrincipalH1GlobalCurvature.tensor G (CocycleCanonicalFrames.frameData G c) z x v w := by
  filter_upwards [CocycleFiniteCurvatureHilbert.curvature_embedding G c (initialEmbedding G c z),
    PrincipalH1GlobalCurvature.tensor_realization G (CocycleCanonicalFrames.frameData G c) z] with x hF ht
  intro v w
  exact (hF v w).trans (congrArg (fun L => L v w) ht).symm

theorem initial_curvature_norm_sq (z : Initial G c) :
    ‖CocycleFiniteCurvatureHilbert.curvature G c (initialEmbedding G c z)‖^2=
      ∫ x, (1/2 : ℝ)*(∑ a : Fin 4, ∑ b : Fin 4,
        ‖CocycleIntrinsicTwoFormL2Space.twoForm G c
          (CocycleFiniteCurvatureHilbert.curvature G c (initialEmbedding G c z)) x
          (orthonormalFrame x a) (orthonormalFrame x b)‖^2) ∂RiemannianVolume.volume :=
  CocycleIntrinsicTwoFormL2Space.norm_sq_eq_integral G c _

theorem initial_zero : initialEmbedding G c (0 : Initial G c)=
    CompactPrincipalReferenceCurvature.referenceGraph G (CocycleCanonicalFrames.frameData G c) :=
  PrincipalH1GlobalCurvature.initialGraph_zero G (CocycleCanonicalFrames.frameData G c)

end
end YangMillsUniqueness.Geometry.CocycleH1InitialRealization
