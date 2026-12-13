import YangMillsUniqueness.Geometry.PrincipalCovariantTest
import YangMillsUniqueness.Geometry.CocycleH1InitialRealization

/-! The concrete geometric weak-flow setting on an actual smooth principal
cocycle: bare L2 finite-curvature connections, intrinsic coefficient and
two-form Hilbert spaces, all genuine smooth Lie-valued spatial tests, and
the complete H1 initial class. The weak variational pairings are actual
metric-volume integrals. This does not assert the Struwe source/PDE or
uniqueness of the resulting weak solutions. -/

namespace YangMillsUniqueness.Geometry.CocycleWeakFlowSetting
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment WeakExterior ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

abbrev Connection := CocycleFiniteCurvatureHilbert.Connection G c
abbrev Coefficient := CocycleIntrinsicL2Space.Space G c
abbrev Curvature := CocycleIntrinsicTwoFormL2Space.Space G c
abbrev Test := SmoothLieBundleTest.Test (E := CocycleCanonicalFrames.Ambient G c) G
abbrev Initial := CocycleH1InitialRealization.Initial G c
abbrev Index := CocycleFiniteCurvatureHilbert.Index G c

def testEmbedding (ψ : Test G c) : Coefficient G c :=
  CocycleIntrinsicL2Space.h1Coefficient G c (SmoothLieBundleTest.h1 G (CocycleCanonicalFrames.frameData G c) ψ)

def covariantTestDerivative (A : Connection G c) (ψ : Test G c) : Curvature G c :=
  CocycleIntrinsicTwoFormL2Space.equivalence G c
    (PrincipalCovariantTest.lieTensor G (CocycleCanonicalFrames.frameData G c)
      (BundleFiniteCurvatureConnection.coefficient G (CocycleCanonicalFrames.frameData G c) A) ψ)

def setting : Model.WeakFlowSetting (Connection G c) (Coefficient G c) (Curvature G c) (Test G c) (Initial G c) where
  coefficient := CocycleFiniteCurvatureHilbert.coefficient G c
  coefficient_injective := CocycleFiniteCurvatureHilbert.coefficient_injective G c
  initialEmbedding := CocycleH1InitialRealization.initialEmbedding G c
  curvature := CocycleFiniteCurvatureHilbert.curvature G c
  testEmbedding := testEmbedding G c
  covariantTestDerivative := covariantTestDerivative G c

theorem initial_coefficient (z : Initial G c) :
    (setting G c).coefficient ((setting G c).initialEmbedding z)=CocycleIntrinsicL2Space.h1Coefficient G c z :=
  CocycleH1InitialRealization.coefficient_embedding G c z

omit [T2Space M] in
theorem testEmbedding_oneForm (ψ : Test G c) :
    ∀ᵐ x ∂RiemannianVolume.volume, ∀ v : TangentSpace I x,
      CocycleAdjointBundles.embed G c x (CocycleIntrinsicL2Space.oneForm G c (testEmbedding G c ψ) x v)=ψ.oneForm x v := by
  filter_upwards [CocycleWeakLieRealization.oneForm_embedding G c
      (SmoothLieBundleTest.h1 G (CocycleCanonicalFrames.frameData G c) ψ),
    SmoothLieBundleTest.oneForm_ae G (CocycleCanonicalFrames.frameData G c) ψ] with x hψ he
  intro v
  exact (hψ v).trans (congrArg (fun L => L v) he).symm

theorem covariantTestDerivative_local (A : Connection G c) (ψ : Test G c) (i : Index G c) :
    CocycleIntrinsicTwoFormL2Space.localValue G c i (covariantTestDerivative G c A ψ)=
      PrincipalCovariantTest.localValue G (CocycleCanonicalFrames.frameData G c)
        (BundleFiniteCurvatureConnection.coefficient G (CocycleCanonicalFrames.frameData G c) A) ψ i := rfl

theorem covariantTestDerivative_tensor (A : Connection G c) (ψ : Test G c) :
    ∀ᵐ x ∂RiemannianVolume.volume, ∀ v w : TangentSpace I x,
      CocycleAdjointBundles.embed G c x
        (CocycleIntrinsicTwoFormL2Space.twoForm G c (covariantTestDerivative G c A ψ) x v w)=
      PrincipalCovariantTest.tensor G (CocycleCanonicalFrames.frameData G c)
        (BundleFiniteCurvatureConnection.coefficient G (CocycleCanonicalFrames.frameData G c) A) ψ x v w := by
  filter_upwards [CocycleLieL2TwoFormRealization.twoForm_embedding G c
      (PrincipalCovariantTest.lieTensor G (CocycleCanonicalFrames.frameData G c)
        (BundleFiniteCurvatureConnection.coefficient G (CocycleCanonicalFrames.frameData G c) A) ψ),
    PrincipalCovariantTest.tensor_realization G (CocycleCanonicalFrames.frameData G c)
      (BundleFiniteCurvatureConnection.coefficient G (CocycleCanonicalFrames.frameData G c) A) ψ] with x hF ht
  intro v w
  exact (hF v w).trans (congrArg (fun L => L v w) ht).symm

theorem covariantTestDerivative_formula (A : Connection G c) (ψ : Test G c) (i : Index G c) :
    ∀ᵐ y ∂domainMeasure (CompactBundleCover.patches i).U, ∀ j k : Fin 4,
      CocycleIntrinsicTwoFormL2Space.localValue G c i (covariantTestDerivative G c A ψ) y j k=
        fderiv ℝ (fun z => BundleOneFormCoordinates.coefficients (CompactBundleCover.frames i)
          (CompactBundleCover.centers i) ψ.oneForm z k) y (EuclideanSpace.basisFun (Fin 4) ℝ j)-
        fderiv ℝ (fun z => BundleOneFormCoordinates.coefficients (CompactBundleCover.frames i)
          (CompactBundleCover.centers i) ψ.oneForm z j) y (EuclideanSpace.basisFun (Fin 4) ℝ k)+
        ⁅BundleFiniteCurvatureConnection.localConnection G (CocycleCanonicalFrames.frameData G c) i
            (BundleFiniteCurvatureConnection.coefficient G (CocycleCanonicalFrames.frameData G c) A) y j,
          BundleOneFormCoordinates.coefficients (CompactBundleCover.frames i) (CompactBundleCover.centers i)
            ψ.oneForm y k⁆-
        ⁅BundleFiniteCurvatureConnection.localConnection G (CocycleCanonicalFrames.frameData G c) i
            (BundleFiniteCurvatureConnection.coefficient G (CocycleCanonicalFrames.frameData G c) A) y k,
          BundleOneFormCoordinates.coefficients (CompactBundleCover.frames i) (CompactBundleCover.centers i)
            ψ.oneForm y j⁆ := by
  filter_upwards [PrincipalCovariantTest.local_formula G (CocycleCanonicalFrames.frameData G c)
      (BundleFiniteCurvatureConnection.coefficient G (CocycleCanonicalFrames.frameData G c) A) ψ i,
    SmoothLieBundleTest.localGraph_derivative_ae G ψ i,SmoothLieBundleTest.boundedValue_ae G ψ i] with y hF hD hψ
  intro j k
  rw [covariantTestDerivative_local,hF j k,hD,hψ]
  rfl

omit [T2Space M] in
theorem test_pairing_integral (v : Coefficient G c) (ψ : Test G c) :
    inner ℝ v (testEmbedding G c ψ)=∫ x, (∑ a : Fin 4,
      CompactReferenceMetric.form (rank := rank) x
        (CocycleAdjointBundles.embed G c x (CocycleIntrinsicL2Space.oneForm G c v x (orthonormalFrame x a)))
        (ψ.oneForm x (orthonormalFrame x a))) ∂RiemannianVolume.volume := by
  rw [CocycleIntrinsicL2Space.inner_eq_integral]
  apply integral_congr_ae
  filter_upwards [testEmbedding_oneForm G c ψ] with x hψ
  simp only [CocycleIntrinsicL2Space.density]
  simp_rw [← CocycleIntrinsicLieEnergy.form_embed G c,hψ]

theorem covariant_pairing_integral (F : Curvature G c) (A : Connection G c) (ψ : Test G c) :
    inner ℝ F (covariantTestDerivative G c A ψ)=∫ x, (1/2 : ℝ)*(∑ a : Fin 4, ∑ b : Fin 4,
      CompactReferenceMetric.form (rank := rank) x
        (CocycleAdjointBundles.embed G c x
          (CocycleIntrinsicTwoFormL2Space.twoForm G c F x (orthonormalFrame x a) (orthonormalFrame x b)))
        (PrincipalCovariantTest.tensor G (CocycleCanonicalFrames.frameData G c)
          (BundleFiniteCurvatureConnection.coefficient G (CocycleCanonicalFrames.frameData G c) A) ψ x
          (orthonormalFrame x a) (orthonormalFrame x b))) ∂RiemannianVolume.volume := by
  rw [CocycleIntrinsicTwoFormL2Space.inner_eq_integral]
  apply integral_congr_ae
  filter_upwards [covariantTestDerivative_tensor G c A ψ] with x hψ
  simp only [CocycleIntrinsicTwoFormL2Space.density]
  simp_rw [← CocycleIntrinsicLieEnergy.form_embed G c,hψ]

end
end YangMillsUniqueness.Geometry.CocycleWeakFlowSetting
