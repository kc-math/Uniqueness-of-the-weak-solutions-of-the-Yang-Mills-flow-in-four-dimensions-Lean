import YangMillsUniqueness.Geometry.LocalizedSmoothLieTest
import YangMillsUniqueness.Geometry.PrincipalCovariantTest

/-! The exact cutoff product rule for the actual covariant derivative of
a genuine global localized Lie bundle test, at a bare spatial L2
connection. The cutoff derivatives are computed from the original
Euclidean scalar test. No connection derivative is introduced. -/

namespace YangMillsUniqueness.Geometry.LocalizedCovariantTestFormula
noncomputable section
open Bundle Manifold MeasureTheory Set Function Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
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
  (i : CompactBundleCover.indices (rank := rank) (E := E))
  (η : Domain → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcompact : HasCompactSupport η)
  (htarget : tsupport η ⊆ (chartAt Domain (CompactBundleCover.centers i)).target)
  (hframe : MapsTo (chartAt Domain (CompactBundleCover.centers i)).symm (tsupport η)
    (CompactBundleCover.frames i).baseSet)
  (q : Domain → Fin 4 → MatrixFiber rank) (hq : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (fun y => q y a))
  (hLie : ∀ y ∈ tsupport η, ∀ a, q y a∈G.lie)
local notation "p" => CompactBundleCover.centers i
local notation "e" => CompactBundleCover.frames i
local notation "ψ" => LocalizedSmoothLieTest.test G d i (CompactBundleCover.centers i)
  η hη hcompact htarget hframe q hq hLie

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem coefficients_eventually {y : Domain} (hy : y∈SmoothBundleFrame.source e e p) (a : Fin 4) :
    (fun z => BundleOneFormCoordinates.coefficients e p (ψ).oneForm z a) =ᶠ[𝓝 y] fun z => η z • q z a := by
  filter_upwards [(SmoothBundleFrame.source_open e e p).mem_nhds hy] with z hz
  exact LocalizedSmoothLieTest.coefficients G d i p η hη hcompact htarget hframe q hq hLie
    (SmoothBundleFrame.source_target e e p hz) (SmoothBundleFrame.source_frames e e p hz).1 a

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem coordinate_derivative {y : Domain} (hy : y∈SmoothBundleFrame.source e e p) (a b : Fin 4) :
    fderiv ℝ (fun z => BundleOneFormCoordinates.coefficients e p (ψ).oneForm z a) y
      (EuclideanSpace.basisFun (Fin 4) ℝ b)=
      (fderiv ℝ η y (EuclideanSpace.basisFun (Fin 4) ℝ b)) • q y a+
        η y • fderiv ℝ (fun z => q z a) y (EuclideanSpace.basisFun (Fin 4) ℝ b) := by
  rw [(coefficients_eventually G d i η hη hcompact htarget hframe q hq hLie hy a).fderiv_eq]
  change fderiv ℝ (η • (fun z => q z a)) y (EuclideanSpace.basisFun (Fin 4) ℝ b)=_
  rw [fderiv_smul (hη.differentiable (by simp) y) ((hq a).differentiable (by simp) y)]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply]
  exact add_comm _ _

theorem local_covariant_formula (a : PrincipalLieL2Atlas.space (E := E) G) :
    ∀ᵐ y ∂domainMeasure (CompactBundleCover.patches i).U, ∀ j k : Fin 4,
      PrincipalCovariantTest.localValue G d a ψ i y j k=
        ((fderiv ℝ η y (EuclideanSpace.basisFun (Fin 4) ℝ j)) • q y k+
          η y • fderiv ℝ (fun z => q z k) y (EuclideanSpace.basisFun (Fin 4) ℝ j))-
        ((fderiv ℝ η y (EuclideanSpace.basisFun (Fin 4) ℝ k)) • q y j+
          η y • fderiv ℝ (fun z => q z j) y (EuclideanSpace.basisFun (Fin 4) ℝ k))+
        ⁅BundleFiniteCurvatureConnection.localConnection G d i a y j,η y • q y k⁆-
        ⁅BundleFiniteCurvatureConnection.localConnection G d i a y k,η y • q y j⁆ := by
  filter_upwards [PrincipalCovariantTest.local_formula G d a ψ i,
    SmoothLieBundleTest.localGraph_derivative_ae G ψ i,SmoothLieBundleTest.boundedValue_ae G ψ i,
    ae_restrict_mem (CompactBundleCover.patches i).open_patch.measurableSet] with y hF hD hv hy
  have hdom : y∈SmoothBundleFrame.source e e p :=
    BundleFiniteCurvatureConnection.compact_reference_domain i ((CompactBundleCover.patches i).patch_compact hy)
  intro j k
  rw [hF j k,hD,hv]
  change fderiv ℝ (fun z => BundleOneFormCoordinates.coefficients e p (ψ).oneForm z k) y
      (EuclideanSpace.basisFun (Fin 4) ℝ j)-
    fderiv ℝ (fun z => BundleOneFormCoordinates.coefficients e p (ψ).oneForm z j) y
      (EuclideanSpace.basisFun (Fin 4) ℝ k)+
    ⁅BundleFiniteCurvatureConnection.localConnection G d i a y j,
      BundleOneFormCoordinates.coefficients e p (ψ).oneForm y k⁆-
    ⁅BundleFiniteCurvatureConnection.localConnection G d i a y k,
      BundleOneFormCoordinates.coefficients e p (ψ).oneForm y j⁆=_
  rw [coordinate_derivative G d i η hη hcompact htarget hframe q hq hLie hdom k j,
    coordinate_derivative G d i η hη hcompact htarget hframe q hq hLie hdom j k,
    LocalizedSmoothLieTest.coefficients G d i p η hη hcompact htarget hframe q hq hLie
      (SmoothBundleFrame.source_target e e p hdom) (SmoothBundleFrame.source_frames e e p hdom).1 k,
    LocalizedSmoothLieTest.coefficients G d i p η hη hcompact htarget hframe q hq hLie
      (SmoothBundleFrame.source_target e e p hdom) (SmoothBundleFrame.source_frames e e p hdom).1 j]

end
end YangMillsUniqueness.Geometry.LocalizedCovariantTestFormula
