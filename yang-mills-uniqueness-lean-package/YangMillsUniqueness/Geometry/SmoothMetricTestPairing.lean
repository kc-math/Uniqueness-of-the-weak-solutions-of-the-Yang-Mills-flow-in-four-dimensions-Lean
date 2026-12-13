import YangMillsUniqueness.Geometry.GeometricPatchEquation
import YangMillsUniqueness.Geometry.GeometricLocalConnection
import YangMillsUniqueness.Geometry.CompactSmoothLieBundleTest
import YangMillsUniqueness.Geometry.MetricPatchCovariantPairing

/-! The actual weighted local smooth-test pairings coincide with those
of one genuine global smooth Lie bundle test. Both value and derivative
classes are identified with the original smooth array. The connection is
the same total reference-plus-L2 physical connection. -/

namespace YangMillsUniqueness.Geometry.SmoothMetricTestPairing
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting GeometricFlowEquation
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

theorem exists_matching_test (i : Index G c) (f : Domain → CoefficientFiber rank)
    (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun y => f y j))
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ (CompactBundleCover.patches i).U)
    (hl : ∀ y j, f y j ∈ G.lie)
    (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (D : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (χ : Lp (CoefficientFiber rank) ∞ (domainMeasure (CompactBundleCover.patches i).U))
    (hQ : Q =ᵐ[domainMeasure (CompactBundleCover.patches i).U] f)
    (hD : D =ᵐ[domainMeasure (CompactBundleCover.patches i).U] fun x => WithLp.toLp 2 (fun j : Fin 4 =>
      WithLp.toLp 2 (fun k : Fin 4 => fderiv ℝ (fun y => f y j) x (EuclideanSpace.single k 1))))
    (hχ : χ =ᵐ[domainMeasure (CompactBundleCover.patches i).U] f) :
    ∃ ψ : Test G c,
      (∀ b : Coefficient G c, testPair G c b ψ = MetricPatchWeakPairing.onePair (CompactBundleCover.patches i)
        (CocycleIntrinsicL2Space.localValue G c i b) Q) ∧
      (∀ (a : Coefficient G c) (F : Curvature G c), curvaturePair G c a F ψ =
        MetricPatchCovariantPairing.curvaturePair (CompactBundleCover.patches i)
          (CocycleIntrinsicTwoFormL2Space.localValue G c i F) D (GeometricLocalConnection.connection G c i a) χ) := by
  obtain ⟨ψ,K,_,hK,hKU,hψ,hcoords,hcov⟩ := CompactSmoothLieBundleTest.exists_test G c i f hf hc hs hl
  refine ⟨ψ,?_,?_⟩
  · intro b
    rw [GeometricPatchEquation.testPair_patch G c i hKU b ψ hψ,MetricPatchWeakPairing.one_eq_integral]
    apply integral_congr_ae
    filter_upwards [hQ,self_mem_ae_restrict (CompactBundleCover.patches i).open_patch.measurableSet] with y hy hyU
    dsimp only [GeometricVariationalDensity.oneCoordinateDensity,MetricPatchWeakPairing.oneIntegrand]
    simp_rw [hcoords y hyU,hy]
  · intro a F
    rw [GeometricPatchEquation.curvaturePair_patch G c i hK hKU a F ψ hψ,MetricPatchCovariantPairing.eq_integral]
    apply integral_congr_ae
    filter_upwards [hcov a,hD,hχ,GeometricLocalConnection.connection_ae G c i a] with y hcovY hDY hχY hAY
    dsimp only [GeometricVariationalDensity.curvatureCoordinateDensity,MetricPatchCovariantPairing.integrand]
    simp only [hcovY,hDY,hχY,hAY,EuclideanSpace.basisFun_apply,PiLp.toLp_apply]

end
end YangMillsUniqueness.Geometry.SmoothMetricTestPairing
