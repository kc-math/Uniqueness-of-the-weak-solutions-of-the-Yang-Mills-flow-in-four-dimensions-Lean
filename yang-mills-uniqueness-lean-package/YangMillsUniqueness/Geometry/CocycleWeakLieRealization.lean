import YangMillsUniqueness.Geometry.CocycleLieFiberRange

/-! Actual Lie-bundle-valued weak forms and weak reference tensors.
Their embeddings equal the existing global ambient weak fields AE.
The restricted intrinsic energy remains Cauchy complete. -/

namespace YangMillsUniqueness.Geometry.CocycleWeakLieRealization
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

abbrev Space := PrincipalLieH1Atlas.space (E := CocycleCanonicalFrames.Ambient G c) G

def oneForm (z : Space G c) (x : M) : TangentSpace I x →L[ℝ] (CocycleAdjointBundles.lieCore G c).Fiber x :=
  G.lie.orthogonalProjectionOnto.comp (CompactIntrinsicEnergy.oneForm z.val x)

def tensor (z : Space G c) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] (CocycleAdjointBundles.lieCore G c).Fiber x :=
  ((ContinuousLinearMap.compL ℝ (TangentSpace I x) (MatrixFiber rank) G.lie) G.lie.orthogonalProjectionOnto).comp
    (CompactWeakReferenceTensor.tensor z.val x)

omit [T2Space M] in
theorem oneForm_embedding (z : Space G c) : ∀ᵐ x ∂RiemannianVolume.volume, ∀ v : TangentSpace I x,
    CocycleAdjointBundles.embed G c x (oneForm G c z x v) = CompactIntrinsicEnergy.oneForm z.val x v := by
  filter_upwards [GlobalWeakLieTensor.one_mem G (CocycleCanonicalFrames.frameData G c) z] with x hx
  intro v
  change G.lie.starProjection (CompactIntrinsicEnergy.oneForm z.val x v) = _
  exact G.lie.starProjection_eq_self_iff.mpr ((CocycleLieFiberRange.mem_fiber_iff G c x _).mp (hx v))

theorem tensor_embedding (z : Space G c) : ∀ᵐ x ∂RiemannianVolume.volume, ∀ v w : TangentSpace I x,
    CocycleAdjointBundles.embed G c x (tensor G c z x v w) = CompactWeakReferenceTensor.tensor z.val x v w := by
  filter_upwards [GlobalWeakLieTensor.tensor_mem G (CocycleCanonicalFrames.frameData G c) z] with x hx
  intro v w
  change G.lie.starProjection (CompactWeakReferenceTensor.tensor z.val x v w) = _
  exact G.lie.starProjection_eq_self_iff.mpr ((CocycleLieFiberRange.mem_fiber_iff G c x _).mp (hx v w))

def energy (z : Space G c) : ℝ := CompactIntrinsicEnergy.energy z.val

theorem exists_uniform_bounds : ∃ l U : ℝ, 0 < l ∧ 0 < U ∧ ∀ z : Space G c,
    l * ‖z‖ ^ 2 ≤ energy G c z ∧ energy G c z ≤ U * ‖z‖ ^ 2 := by
  obtain ⟨l,U,hl,hU,hb⟩ := CompactPrincipalReference.intrinsic_uniform_bounds G (CocycleCanonicalFrames.frameData G c)
  exact ⟨l,U,hl,hU,fun z => hb z.val⟩

theorem complete (z : ℕ → Space G c)
    (hz : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, energy G c (z m-z n) < ε) :
    ∃ w : Space G c, Tendsto (fun n => energy G c (z n-w)) atTop (𝓝 0) := by
  obtain ⟨l,U,hl,_,hb⟩ := exists_uniform_bounds G c
  exact CompleteEnergySpace.complete (energy G c) hl hb z hz

end
end YangMillsUniqueness.Geometry.CocycleWeakLieRealization
