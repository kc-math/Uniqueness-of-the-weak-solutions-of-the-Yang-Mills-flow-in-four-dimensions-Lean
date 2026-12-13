import YangMillsUniqueness.Geometry.PrincipalLieL2Atlas
import YangMillsUniqueness.Geometry.CocycleLieFiberRange
import YangMillsUniqueness.Geometry.PrincipalAssociatedLieTopology

/-! Concrete global L2 forms in the genuine associated adjoint Lie bundle.
The ambient atlas constraint is equivalent to intrinsic Lie-fiber
membership. Projection constructs associated-bundle values everywhere
and their inclusion equals the actual global L2 section AE. Values also
have the existing principal-orbit quotient interpretation. No spatial
weak derivative, H1 representative, or curvature premise is imposed. -/

namespace YangMillsUniqueness.Geometry.CocycleLieL2Realization
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [CompactSpace M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

abbrev Space := PrincipalLieL2Atlas.space (E := CocycleCanonicalFrames.Ambient G c) G

instance completeSpace : CompleteSpace (Space G c) := by infer_instance

def oneForm (z : Space G c) (x : M) : TangentSpace I x →L[ℝ] (CocycleAdjointBundles.lieCore G c).Fiber x :=
  G.lie.orthogonalProjectionOnto.comp (PrincipalLieL2Atlas.representative G z x)

theorem oneForm_embedding (z : Space G c) : ∀ᵐ x ∂RiemannianVolume.volume, ∀ v : TangentSpace I x,
    CocycleAdjointBundles.embed G c x (oneForm G c z x v)=PrincipalLieL2Atlas.representative G z x v := by
  filter_upwards [PrincipalLieL2Atlas.representative_mem G (CocycleCanonicalFrames.frameData G c) z] with x hx
  intro v
  change G.lie.starProjection (PrincipalLieL2Atlas.representative G z x v)=_
  exact G.lie.starProjection_eq_self_iff.mpr ((CocycleLieFiberRange.mem_fiber_iff G c x _).mp (hx v))

theorem oneForm_embedding_map (z : Space G c) : ∀ᵐ x ∂RiemannianVolume.volume,
    (CocycleAdjointBundles.embed G c x).comp (oneForm G c z x)=PrincipalLieL2Atlas.representative G z x := by
  filter_upwards [oneForm_embedding G c z] with x hx
  exact ContinuousLinearMap.ext hx

theorem oneForm_ae_injective {z w : Space G c}
    (he : ∀ᵐ x ∂RiemannianVolume.volume, oneForm G c z x=oneForm G c w x) : z=w := by
  apply PrincipalLieL2Atlas.representative_ae_injective G
  filter_upwards [oneForm_embedding_map G c z,oneForm_embedding_map G c w,he] with x hz hw he
  rw [← hz,← hw,he]

theorem oneForm_norm (z : Space G c) : ∀ᵐ x ∂RiemannianVolume.volume, ∀ v : TangentSpace I x,
    ‖oneForm G c z x v‖=‖PrincipalLieL2Atlas.representative G z x v‖ := by
  filter_upwards [oneForm_embedding G c z] with x hx
  intro v
  rw [← hx v,CocycleAdjointBundles.norm_embed]

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem associated_coordinates (z : Space G c) (j : ι) {x : M} (hx : x ∈ c.baseSet j) (v : TangentSpace I x) :
    ((CocycleAdjointBundles.ambientCore G c).localTriv j).continuousLinearMapAt ℝ x
      (CocycleAdjointBundles.embed G c x (oneForm G c z x v))=
      (((CocycleAdjointBundles.lieCore G c).localTriv j).continuousLinearMapAt ℝ x
        (oneForm G c z x v) : G.lie) :=
  CocycleAdjointBundles.embed_coordinates G c j hx (oneForm G c z x v)

def associatedValue (z : Space G c) (x : M) (v : TangentSpace I x) : PrincipalAssociatedLie.Associated G c :=
  ⟨x,oneForm G c z x v⟩

def principalOrbit (z : Space G c) (x : M) (v : TangentSpace I x) : Quotient (PrincipalAssociatedLie.setoid G c) :=
  (PrincipalAssociatedLieTopology.quotientHomeomorph G c).symm (associatedValue G c z x v)

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem principalOrbit_value (z : Space G c) (x : M) (v : TangentSpace I x) :
    PrincipalAssociatedLieTopology.quotientHomeomorph G c (principalOrbit G c z x v)=associatedValue G c z x v :=
  Homeomorph.apply_symm_apply _ _

theorem associatedValue_embedding (z : Space G c) : ∀ᵐ x ∂RiemannianVolume.volume, ∀ v : TangentSpace I x,
    CocycleAdjointBundles.embed G c x (associatedValue G c z x v).snd=PrincipalLieL2Atlas.representative G z x v :=
  oneForm_embedding G c z

abbrev SectionFiber (x : M) := TangentSpace I x →L[ℝ] (CocycleAdjointBundles.lieCore G c).Fiber x

def globalClass (z : Space G c) : AESectionClass.Space RiemannianVolume.volume (SectionFiber G c) :=
  AESectionClass.mk RiemannianVolume.volume (SectionFiber G c) (oneForm G c z)

omit [BorelSpace M] [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem globalClass_representative (z : Space G c) : ∀ᵐ x ∂RiemannianVolume.volume,
    AESectionClass.representative RiemannianVolume.volume (SectionFiber G c) (globalClass G c z) x=oneForm G c z x :=
  AESectionClass.representative_mk _ _ _

theorem globalClass_injective : Function.Injective (globalClass G c) := by
  intro z w he
  apply oneForm_ae_injective G c
  exact (AESectionClass.mk_eq_iff RiemannianVolume.volume (SectionFiber G c) _ _).mp he

end
end YangMillsUniqueness.Geometry.CocycleLieL2Realization
