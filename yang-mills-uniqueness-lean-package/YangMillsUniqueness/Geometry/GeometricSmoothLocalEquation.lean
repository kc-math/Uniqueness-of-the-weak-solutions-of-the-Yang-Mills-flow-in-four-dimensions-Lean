import YangMillsUniqueness.Geometry.SmoothMetricTestPairing
import YangMillsUniqueness.Geometry.MetricWeakTestTimeLimit

/-! The actual global geometric flow equation supplies the weighted
local equation for every compact smooth Lie array, with its same L2
value/derivative and L-infinity realizations. No local PDE is assumed. -/

namespace YangMillsUniqueness.Geometry.GeometricSmoothLocalEquation
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting GeometricFlowEquation
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

theorem smooth_local_equation {a : ℝ → Coefficient G c} {F : ℝ → Curvature G c} {T : ℝ}
    (hPDE : DistributionalFlow G c a F T) (i : Index G c) (f : Domain → CoefficientFiber rank)
    (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun y => f y j))
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ (CompactBundleCover.patches i).U)
    (hl : ∀ y j, f y j ∈ G.lie)
    (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (D : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
    (χ : Lp (CoefficientFiber rank) ∞ (domainMeasure (CompactBundleCover.patches i).U))
    (hQ : Q =ᵐ[domainMeasure (CompactBundleCover.patches i).U] f)
    (hD : D =ᵐ[domainMeasure (CompactBundleCover.patches i).U] fun x => WithLp.toLp 2 (fun j : Fin 4 =>
      WithLp.toLp 2 (fun k : Fin 4 => fderiv ℝ (fun y => f y j) x (EuclideanSpace.single k 1))))
    (hχ : χ =ᵐ[domainMeasure (CompactBundleCover.patches i).U] f)
    (θ : ℝ → ℝ) (hθ : Model.IsTimeTest T θ) :
    (∫ t in Icc 0 T, MetricWeakTestTimeLimit.timeIntegrand (CompactBundleCover.patches i)
      (fun t => CocycleIntrinsicL2Space.localValue G c i (a t))
      (fun t => GeometricLocalConnection.connection G c i (a t))
      (fun t => CocycleIntrinsicTwoFormL2Space.localValue G c i (F t)) Q D χ θ t) = 0 := by
  obtain ⟨ψ,hOne,hTwo⟩ := SmoothMetricTestPairing.exists_matching_test G c i f hf hc hs hl Q D χ hQ hD hχ
  have hp := hPDE ψ θ hθ
  simpa only [hOne,hTwo,MetricWeakTestTimeLimit.timeIntegrand] using hp

end
end YangMillsUniqueness.Geometry.GeometricSmoothLocalEquation
