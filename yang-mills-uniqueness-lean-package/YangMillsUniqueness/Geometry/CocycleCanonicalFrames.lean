import YangMillsUniqueness.Geometry.CocycleAdjointBundles
import YangMillsUniqueness.Geometry.CompactPrincipalReference

/-! The smooth adjoint frame datum required by the previous reference
construction is now derived for the actual constructed adjoint bundle,
including the canonical compact cover chosen by that construction. -/

namespace YangMillsUniqueness.Geometry.CocycleCanonicalFrames
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

abbrev Ambient := (CocycleAdjointBundles.ambientCore G c).Fiber

variable [CompactSpace M]

def frameIndex (j : CompactBundleCover.indices (rank := rank) (E := Ambient G c)) : ι := c.indexAt j.val

theorem frame_base (j : CompactBundleCover.indices (rank := rank) (E := Ambient G c)) :
    (CompactBundleCover.frames (rank := rank) (E := Ambient G c) j).baseSet = c.baseSet (frameIndex G c j) := rfl

def frameData : PrincipalFrameCocycle.Data G (CompactBundleCover.frames (rank := rank) (E := Ambient G c)) where
  transition i j x := G.mat (c.transition (frameIndex G c i) (frameIndex G c j) x)
  smooth i j := c.smooth (frameIndex G c i) (frameIndex G c j)
  group_mem i j x _ := G.mat_mem (c.transition (frameIndex G c i) (frameIndex G c j) x)
  cocycle i j k x hi hj hk := by
    have he := congrArg G.mat (c.cocycle (frameIndex G c i) (frameIndex G c j) (frameIndex G c k) x hi hj hk)
    simpa only [G.mat_mul] using he
  action i j x hx u :=
    (CocycleAdjointBundles.ambientCore G c).trivializationAt_coordChange_eq hx u

variable [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]

theorem intrinsic_complete
    (z : ℕ → CompactIntrinsicEnergy.Atlas (rank := rank) (E := Ambient G c))
    (hz : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, CompactIntrinsicEnergy.energy (z m-z n) < ε) :
    ∃ w : CompactIntrinsicEnergy.Atlas (rank := rank) (E := Ambient G c),
      Filter.Tendsto (fun n => CompactIntrinsicEnergy.energy (z n-w)) Filter.atTop (𝓝 0) :=
  CompactPrincipalReference.intrinsic_complete G (frameData G c) z hz

end
end YangMillsUniqueness.Geometry.CocycleCanonicalFrames
