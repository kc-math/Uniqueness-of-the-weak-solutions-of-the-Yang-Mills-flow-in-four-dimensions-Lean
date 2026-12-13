import YangMillsUniqueness.Geometry.CocycleWeakFlowSetting

/-! The actual local total connection is the smooth reference plus the
continuous local L2 deviation. It has the same representatives as the
existing geometric connection and preserves continuity of physical curves.
No spatial derivative of those physical curves is assumed. -/

namespace YangMillsUniqueness.Geometry.GeometricLocalConnection
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

def connection (i : Index G c) (a : Coefficient G c) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U) :=
  BundleFiniteCurvatureConnection.referenceLp G (CocycleCanonicalFrames.frameData G c) i+
    CocycleIntrinsicL2Space.localValue G c i a

theorem connection_eq (i : Index G c) (a : Coefficient G c) :
    connection G c i a = BundleFiniteCurvatureConnection.localConnectionLp G
      (CocycleCanonicalFrames.frameData G c) i ((CocycleIntrinsicL2Space.equivalence G c).symm a) := rfl

theorem connection_ae (i : Index G c) (a : Coefficient G c) :
    connection G c i a =ᵐ[domainMeasure (CompactBundleCover.patches i).U]
      BundleFiniteCurvatureConnection.localConnection G (CocycleCanonicalFrames.frameData G c) i
        ((CocycleIntrinsicL2Space.equivalence G c).symm a) :=
  BundleFiniteCurvatureConnection.localConnectionLp_ae G (CocycleCanonicalFrames.frameData G c) i _

theorem continuous_connection (i : Index G c) : Continuous (connection G c i) :=
  continuous_const.add (CocycleIntrinsicL2Space.localValue G c i).continuous

theorem continuousOn_connection {X : Type*} [TopologicalSpace X] (i : Index G c)
    {a : X → Coefficient G c} {S : Set X} (ha : ContinuousOn a S) :
    ContinuousOn (fun t => connection G c i (a t)) S :=
  (continuous_connection G c i).comp_continuousOn ha

end
end YangMillsUniqueness.Geometry.GeometricLocalConnection
