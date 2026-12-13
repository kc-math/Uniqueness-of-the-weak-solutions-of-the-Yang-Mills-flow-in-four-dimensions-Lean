import YangMillsUniqueness.Geometry.LocalizedMetricFlowEquation
import YangMillsUniqueness.Spatial.CompactSmoothTestCutoff

/-! Every actual compact smooth Lie one-form array inside a coordinate
patch gives a genuine global smooth Lie bundle test with exactly that
array. Its covariant coordinate tensor contains the original derivatives
and the total physical potential; cutoff terms are cancelled by the
proved differentiated product identity. -/

namespace YangMillsUniqueness.Geometry.CompactSmoothLieBundleTest
noncomputable section
open Bundle Manifold MeasureTheory Set Function Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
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

theorem exists_test (i : Index G c) (f : Domain → CoefficientFiber rank)
    (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun y => f y j))
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ (CompactBundleCover.patches i).U)
    (hl : ∀ y j, f y j ∈ G.lie) :
    ∃ (ψ : Test G c) (K : Set Domain), tsupport f ⊆ K ∧ IsCompact K ∧ K ⊆ (CompactBundleCover.patches i).U ∧
      (∀ x ∉ (chartAt Domain (CompactBundleCover.centers i)).symm '' K, ψ.oneForm x = 0) ∧
      (∀ y ∈ (CompactBundleCover.patches i).U, ∀ j,
        BundleOneFormCoordinates.coefficients (CompactBundleCover.frames i) (CompactBundleCover.centers i)
          ψ.oneForm y j = f y j) ∧
      (∀ a : Coefficient G c, ∀ᵐ y ∂domainMeasure (CompactBundleCover.patches i).U, ∀ j k : Fin 4,
        PrincipalCovariantTest.localValue G (CocycleCanonicalFrames.frameData G c)
          ((CocycleIntrinsicL2Space.equivalence G c).symm a) ψ i y j k =
          fderiv ℝ (fun z => f z k) y (EuclideanSpace.basisFun (Fin 4) ℝ j)-
            fderiv ℝ (fun z => f z j) y (EuclideanSpace.basisFun (Fin 4) ℝ k)+
            ⁅BundleFiniteCurvatureConnection.localConnection G (CocycleCanonicalFrames.frameData G c) i
              ((CocycleIntrinsicL2Space.equivalence G c).symm a) y j,f y k⁆-
            ⁅BundleFiniteCurvatureConnection.localConnection G (CocycleCanonicalFrames.frameData G c) i
              ((CocycleIntrinsicL2Space.equivalence G c).symm a) y k,f y j⁆) := by
  obtain ⟨η,hη,hηc,hηU,_,hηf⟩ := CompactSmoothTestCutoff.exists_cutoff
    (CompactBundleCover.patches i).open_patch f hc hs
  have he (y : Domain) (j : Fin 4) : η y • f y j = f y j :=
    congrArg (fun A : CoefficientFiber rank => A j) (hηf y)
  have hsf : support f ⊆ support η := by
    intro y hy hyη
    apply hy
    have heq := hηf y
    rw [hyη,zero_smul] at heq
    exact heq.symm
  have hts : tsupport f ⊆ tsupport η := closure_mono hsf
  let ψ := LocalizedMetricFlowEquation.test G c i η hη hηc hηU (fun y j => f y j) hf (fun y _ j => hl y j)
  refine ⟨ψ,tsupport η,hts,hηc,hηU,?_,?_,?_⟩
  · intro x hx
    exact LocalizedSmoothLieTest.zero_outside G (CocycleCanonicalFrames.frameData G c) i
      (CompactBundleCover.centers i) η hη hηc _ _ (fun y j => f y j) hf (fun y _ j => hl y j) hx
  · intro y hy j
    exact (LocalizedMetricFlowEquation.test_coordinates G c i η hη hηc hηU
      (fun y j => f y j) hf (fun y _ j => hl y j) hy j).trans (he y j)
  · intro a
    filter_upwards [LocalizedMetricFlowEquation.covariant_coordinates G c i η hη hηc hηU
      (fun y j => f y j) hf (fun y _ j => hl y j) a] with y hy
    intro j k
    rw [hy j k]
    dsimp only [LocalizedMetricFlowEquation.coordinateOperator]
    rw [CompactSmoothTestCutoff.derivative_cutoff_eq hη (hf k) (fun z => he z k),
      CompactSmoothTestCutoff.derivative_cutoff_eq hη (hf j) (fun z => he z j),he y k,he y j]

end
end YangMillsUniqueness.Geometry.CompactSmoothLieBundleTest
