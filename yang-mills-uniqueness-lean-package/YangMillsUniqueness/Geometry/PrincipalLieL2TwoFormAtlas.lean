import YangMillsUniqueness.Geometry.BundleAtlasL2TensorGluing
import YangMillsUniqueness.Geometry.BundleFiniteCurvatureLie
import YangMillsUniqueness.Analysis.L2ClosedSubmodule

/-! The closed proper-Lie subspace of the actual compatible L2 two-form
atlas. All pairs of tangent vectors lie in the intrinsic Lie fiber off
one volume-null set. Curvature belongs to this space by the weak equation,
without an additional Lie-valued-curvature or spatial H1 assumption. -/

namespace YangMillsUniqueness.Geometry.PrincipalLieL2TwoFormAtlas
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [CompactSpace M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  (G : ClosedMatrixGroup rank)

abbrev Atlas := BundleAtlasL2TensorSpace.compactTwoFormSpace (rank := rank) (E := E)
abbrev Index := CompactBundleCover.indices (rank := rank) (E := E)
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := E)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := E)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := E)

abbrev localValue (i : Index (rank := rank) (E := E)) :=
  (BundleAtlasL2TensorSpace.localValue centers patches frames i).comp
    (BundleAtlasL2TensorSpace.skew centers patches frames).subtypeL

def entry (i : Index (rank := rank) (E := E)) (a b : Fin 4) : Atlas (rank := rank) (E := E) →L[ℝ]
    Lp (MatrixFiber rank) 2 (domainMeasure (patches i).U) :=
  (BundleAtlasL2TensorSpace.entry centers patches frames i a b).comp
    (BundleAtlasL2TensorSpace.skew centers patches frames).subtypeL

def constraint (i : Index (rank := rank) (E := E)) (a b : Fin 4) :=
  (L2ClosedSubmodule.residual (domainMeasure (patches i).U) G.lie).comp
    (entry (rank := rank) (E := E) i a b)

def space : Submodule ℝ (Atlas (rank := rank) (E := E)) :=
  ⨅ i : Index (rank := rank) (E := E), ⨅ a : Fin 4, ⨅ b : Fin 4,
    LinearMap.ker (constraint G i a b).toLinearMap

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem mem_iff (z : Atlas (rank := rank) (E := E)) : z∈space G ↔
    ∀ i : Index (rank := rank) (E := E), ∀ᵐ y ∂domainMeasure (patches i).U,
      ∀ a b : Fin 4, localValue i z y a b∈G.lie := by
  have he : z∈space G ↔ ∀ i a b, ∀ᵐ y ∂domainMeasure (patches i).U, entry i a b z y∈G.lie := by
    simp only [space,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe,constraint,ContinuousLinearMap.comp_apply]
    exact forall_congr' fun i => forall_congr' fun a => forall_congr' fun b =>
      L2ClosedSubmodule.mem_space_iff (domainMeasure (patches i).U) G.lie (entry i a b z)
  rw [he]
  have hc (i : Index (rank := rank) (E := E)) (a b : Fin 4) :
      entry i a b z =ᵐ[domainMeasure (patches i).U] fun y => localValue i z y a b :=
    BundleAtlasL2TensorSpace.entry_ae centers patches frames i a b z.val
  constructor
  · intro hz i
    have h (a b : Fin 4) : ∀ᵐ y ∂domainMeasure (patches i).U, localValue i z y a b∈G.lie := by
      filter_upwards [hz i a b,hc i a b] with y hy he
      rwa [he] at hy
    exact ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => h a b
  · intro hz i a b
    filter_upwards [hz i,hc i a b] with y hy he
    rw [he]
    exact hy a b

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem isClosed : IsClosed (space (E := E) G : Set (Atlas (rank := rank) (E := E))) := by
  simp only [space,Submodule.coe_iInf]
  exact isClosed_iInter fun i => isClosed_iInter fun a => isClosed_iInter fun b =>
    ContinuousLinearMap.isClosed_ker (constraint G i a b)

instance complete : CompleteSpace (space (E := E) G) := (isClosed G).completeSpace_coe

def representative (z : space (E := E) G) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x :=
  BundleAtlasL2TensorGluing.compactGlued z.val.val x

theorem representative_coefficients (z : space (E := E) G) (i : Index (rank := rank) (E := E)) :
    ∀ᵐ y ∂domainMeasure (patches i).U, ∀ a b : Fin 4,
      BundleTwoTensorCoordinates.coefficients (frames i) (centers i) (representative G z) y a b=
        localValue i z.val y a b :=
  BundleAtlasL2TensorGluing.compact_coefficients z.val.val i

theorem representative_ae_injective {z w : space (E := E) G}
    (he : ∀ᵐ x ∂RiemannianVolume.volume, representative G z x=representative G w x) : z=w :=
  Subtype.ext (Subtype.ext (BundleAtlasL2TensorGluing.glued_ae_injective centers patches frames
    CompactBundleCover.frame_domain CompactBundleCover.covers he))

variable (d : PrincipalFrameCocycle.Data G (CompactBundleCover.frames (rank := rank) (E := E)))

include d in
theorem representative_mem_on_patch (z : space (E := E) G) (i : Index (rank := rank) (E := E)) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (patches i).region,
      ∀ v w : TangentSpace I x, representative G z x v w∈AdjointLieFiber.fiber (E := E) G x := by
  apply (RiemannianPatchAE.ae_iff (patches i)).mpr
  have hb := BundleAtlasL2TensorGluing.glued_ae centers patches frames CompactBundleCover.frame_domain
    CompactBundleCover.covers z.val.val i
  filter_upwards [(RiemannianPatchAE.ae_iff (patches i)).mp hb,
    (mem_iff G z.val).mp z.property i,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y hb hz hy
  intro v w
  have hf := CompactBundleCover.frame_domain i hy
  apply (AdjointLieFiber.mem_iff G d i hf _).mpr
  change representative G z _=_ at hb
  rw [hb]
  simp only [BundleAtlasL2TensorGluing.localTensor]
  rw [BundleTwoTensorCoordinates.target_coordinates (frames i) (centers i) _ hf,
    (chartAt Domain (centers i)).right_inv ((patches i).patch_target hy)]
  simp only [BundleCotangentMetric.tensor_apply,BundleCotangentMetric.form_apply]
  exact G.lie.sum_mem (fun j _ => G.lie.smul_mem _
    (G.lie.sum_mem (fun k _ => G.lie.smul_mem _ (hz j k))))

include d in
theorem representative_mem (z : space (E := E) G) :
    ∀ᵐ x ∂RiemannianVolume.volume, ∀ v w : TangentSpace I x,
      representative G z x v w∈AdjointLieFiber.fiber (E := E) G x := by
  have hc : (⋃ i : Index (rank := rank) (E := E), (patches i).region)=univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr (CompactBundleCover.covers (rank := rank) (E := E) x)
  have h := (ae_restrict_iUnion_iff _ _).mpr (representative_mem_on_patch G d z)
  rwa [hc,Measure.restrict_univ] at h

include d in
theorem mem_of_global (z : Atlas (rank := rank) (E := E))
    (hz : ∀ᵐ x ∂RiemannianVolume.volume, ∀ v w : TangentSpace I x,
      BundleAtlasL2TensorGluing.compactGlued z.val x v w∈AdjointLieFiber.fiber (E := E) G x) : z∈space G := by
  apply (mem_iff G z).mpr
  intro i
  filter_upwards [(RiemannianPatchAE.ae_iff (patches i)).mp (ae_restrict_of_ae hz),
    BundleAtlasL2TensorGluing.compact_coefficients z.val i,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y hz hc hy
  intro a b
  have hf := (AdjointLieFiber.mem_iff G d i (CompactBundleCover.frame_domain i hy) _).mp
    (hz (frame (centers i) _ a) (frame (centers i) _ b))
  change BundleTwoTensorCoordinates.coefficients (frames i) (centers i)
    (BundleAtlasL2TensorGluing.compactGlued z.val) y a b∈G.lie at hf
  rw [hc a b] at hf
  exact hf

include d in
theorem mem_iff_global (z : Atlas (rank := rank) (E := E)) : z∈space G ↔
    ∀ᵐ x ∂RiemannianVolume.volume, ∀ v w : TangentSpace I x,
      BundleAtlasL2TensorGluing.compactGlued z.val x v w∈AdjointLieFiber.fiber (E := E) G x :=
  ⟨fun hz => representative_mem G d ⟨z,hz⟩,mem_of_global G d z⟩

variable [T2Space M]

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem curvature_mem (a : BundleFiniteCurvatureConnection.Deviation (E := E) G)
    (F : Atlas (rank := rank) (E := E)) (hF : BundleFiniteCurvatureConnection.Satisfies G d a F) : F∈space G :=
  (mem_iff G F).mpr (BundleFiniteCurvatureLie.local_mem G d a F hF)

end
end YangMillsUniqueness.Geometry.PrincipalLieL2TwoFormAtlas
