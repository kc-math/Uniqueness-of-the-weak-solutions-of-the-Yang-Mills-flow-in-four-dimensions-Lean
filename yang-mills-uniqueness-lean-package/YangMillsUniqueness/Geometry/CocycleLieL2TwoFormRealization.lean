import YangMillsUniqueness.Geometry.PrincipalLieL2TwoFormAtlas
import YangMillsUniqueness.Geometry.CocycleLieFiberRange

/-! Actual global L2 alternating tensors in the associated adjoint Lie
bundle, obtained from the closed proper-Lie atlas. Projection supplies
values everywhere and agrees with the ambient glued tensor AE. -/

namespace YangMillsUniqueness.Geometry.CocycleLieL2TwoFormRealization
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [CompactSpace M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

abbrev Space := PrincipalLieL2TwoFormAtlas.space (E := CocycleCanonicalFrames.Ambient G c) G
instance completeSpace : CompleteSpace (Space G c) := by infer_instance

def twoForm (z : Space G c) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] (CocycleAdjointBundles.lieCore G c).Fiber x :=
  ((ContinuousLinearMap.compL ℝ (TangentSpace I x) (MatrixFiber rank) G.lie) G.lie.orthogonalProjectionOnto).comp
    (PrincipalLieL2TwoFormAtlas.representative G z x)

theorem twoForm_embedding (z : Space G c) : ∀ᵐ x ∂RiemannianVolume.volume, ∀ v w : TangentSpace I x,
    CocycleAdjointBundles.embed G c x (twoForm G c z x v w)=PrincipalLieL2TwoFormAtlas.representative G z x v w := by
  filter_upwards [PrincipalLieL2TwoFormAtlas.representative_mem G (CocycleCanonicalFrames.frameData G c) z] with x hx
  intro v w
  change G.lie.starProjection (PrincipalLieL2TwoFormAtlas.representative G z x v w)=_
  exact G.lie.starProjection_eq_self_iff.mpr ((CocycleLieFiberRange.mem_fiber_iff G c x _).mp (hx v w))

theorem twoForm_ae_injective {z w : Space G c}
    (he : ∀ᵐ x ∂RiemannianVolume.volume, twoForm G c z x=twoForm G c w x) : z=w := by
  apply PrincipalLieL2TwoFormAtlas.representative_ae_injective G
  filter_upwards [twoForm_embedding G c z,twoForm_embedding G c w,he] with x hz hw he
  ext v u
  rw [← hz,← hw,he]

theorem twoForm_norm (z : Space G c) : ∀ᵐ x ∂RiemannianVolume.volume, ∀ v w : TangentSpace I x,
    ‖twoForm G c z x v w‖=‖PrincipalLieL2TwoFormAtlas.representative G z x v w‖ := by
  filter_upwards [twoForm_embedding G c z] with x hx
  intro v w
  rw [← hx v w,CocycleAdjointBundles.norm_embed]

theorem twoForm_skew (z : Space G c) : ∀ᵐ x ∂RiemannianVolume.volume, ∀ v w : TangentSpace I x,
    twoForm G c z x v w= -twoForm G c z x w v := by
  filter_upwards [BundleAtlasL2TensorGluing.compact_skew z.val] with x hx
  intro v w
  change G.lie.orthogonalProjectionOnto (BundleAtlasL2TensorGluing.compactGlued z.val.val x v w)=
    -G.lie.orthogonalProjectionOnto (BundleAtlasL2TensorGluing.compactGlued z.val.val x w v)
  rw [hx v w,map_neg]

theorem twoForm_alternating (z : Space G c) : ∀ᵐ x ∂RiemannianVolume.volume, ∀ v : TangentSpace I x,
    twoForm G c z x v v=0 := by
  filter_upwards [BundleAtlasL2TensorGluing.compact_alternating z.val] with x hx
  intro v
  change G.lie.orthogonalProjectionOnto (BundleAtlasL2TensorGluing.compactGlued z.val.val x v v)=0
  rw [hx v,map_zero]

end
end YangMillsUniqueness.Geometry.CocycleLieL2TwoFormRealization
