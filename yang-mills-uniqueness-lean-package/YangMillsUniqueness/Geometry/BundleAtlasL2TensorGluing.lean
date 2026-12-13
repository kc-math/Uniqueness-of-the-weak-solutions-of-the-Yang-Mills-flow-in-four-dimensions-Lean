import YangMillsUniqueness.Geometry.BundleAtlasL2TensorSpace
import YangMillsUniqueness.Geometry.LocalTwoTensorMeasurable
import YangMillsUniqueness.Geometry.AESectionGluing
import YangMillsUniqueness.Geometry.BundleOverlapWindows
import YangMillsUniqueness.Geometry.AELocality

/-! Genuine global measurable bundle two-tensors represented by the
complete L2 atlas. Actual overlap compatibility gives Riemannian-volume
AE agreement, coefficient recovery and uniqueness. The closed skew
subspace reconstructs alternating tensors on all tangent vectors outside
one volume-null set. No canonical curvature or PDE is supplied. -/

namespace YangMillsUniqueness.Geometry.BundleAtlasL2TensorGluing
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance (n : ℕ) : MeasurableSpace (TensorFiber n) := borel _
local instance (n : ℕ) : BorelSpace (TensorFiber n) := ⟨rfl⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  {ι : Type*} [Fintype ι] (centers : ι → M) (patches : ∀ i, Patch (centers i))
  (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ i, MemTrivializationAtlas (frames i)]

def localTensor (z : BundleAtlasL2TensorSpace.Space centers patches frames) (i : ι) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x :=
  BundleTwoTensorCoordinates.lift (frames i) (centers i)
    (fun y a b => BundleAtlasL2TensorSpace.localValue centers patches frames i z y a b) x

variable (hE : ∀ i, MapsTo (chartAt Domain (centers i)).symm (patches i).U (frames i).baseSet)

include hE in
theorem window_agreement_coordinates (z : BundleAtlasL2TensorSpace.Space centers patches frames) (i j : ι)
    (o : BundleAtlasH1Space.Overlap centers patches frames i j) :
    ∀ᵐ y ∂domainMeasure o.U,
      localTensor centers patches frames z i ((chartAt Domain o.center).symm y)=
        localTensor centers patches frames z j ((chartAt Domain o.center).symm y) := by
  letI := o.frame_mem
  have hl := BundleTwoTensorLpTransport.transport_lift_ae (frames i) o.frame
    (BundleOverlapWeakH1.leftWindow2 o) o.center (centers i) (patches i) (hE i)
    o.left_source o.left_agrees o.left_base o.left_frame_domain o.left_image
    (BundleAtlasL2TensorSpace.localValue centers patches frames i z)
  have hr := BundleTwoTensorLpTransport.transport_lift_ae (frames j) o.frame
    (BundleOverlapWeakH1.rightWindow2 o) o.center (centers j) (patches j) (hE j)
    o.right_source o.right_agrees o.right_base o.right_frame_domain o.right_image
    (BundleAtlasL2TensorSpace.localValue centers patches frames j z)
  filter_upwards [hl,hr,ae_restrict_mem o.open_patch.measurableSet] with y hl hr hy
  apply BundleTwoTensorCoordinates.coefficients_injective o.frame o.center _ _
    ((BundleOverlapRegion.patch o).patch_target hy) (o.left_frame_domain (o.compact_left (o.patch_compact hy))).2
  intro a b
  calc
    _ = BundleAtlasL2TensorSpace.leftMap centers patches frames ⟨i,j,o⟩
        (BundleAtlasL2TensorSpace.localValue centers patches frames i z) y a b := (hl a b).symm
    _ = BundleAtlasL2TensorSpace.rightMap centers patches frames ⟨i,j,o⟩
        (BundleAtlasL2TensorSpace.localValue centers patches frames j z) y a b := by
      rw [BundleAtlasL2TensorSpace.overlap centers patches frames z ⟨i,j,o⟩]
    _ = _ := hr a b

variable [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]

include hE in
theorem pairwise_agreement (z : BundleAtlasL2TensorSpace.Space centers patches frames) (i j : ι) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict ((patches i).region ∩ (patches j).region),
      localTensor centers patches frames z i x=localTensor centers patches frames z j x := by
  apply AELocality.of_open_neighborhoods
  intro x hx
  obtain ⟨o,ho⟩ := BundleOverlapWindows.exists_window centers patches frames hE i j hx.1 hx.2
  exact ⟨BundleOverlapRegion.region o,BundleOverlapRegion.region_open o,ho,
    (RiemannianPatchAE.ae_iff (BundleOverlapRegion.patch o)).mpr
      (window_agreement_coordinates centers patches frames hE z i j o)⟩

variable (hcover : ∀ x : M, ∃ i : ι, x∈(patches i).region)

def glued (z : BundleAtlasL2TensorSpace.Space centers patches frames) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x :=
  AESectionGluing.glue (fun i => (patches i).region) hcover (localTensor centers patches frames z) x

include hE in
theorem glued_ae (z : BundleAtlasL2TensorSpace.Space centers patches frames) (i : ι) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (patches i).region,
      glued centers patches frames hcover z x=localTensor centers patches frames z i x :=
  AESectionGluing.glue_ae RiemannianVolume.volume (fun i => (patches i).region)
    (fun i => (patches i).region_open.measurableSet) hcover (localTensor centers patches frames z)
    (pairwise_agreement centers patches frames hE z) i

include hE in
theorem glued_coefficients (z : BundleAtlasL2TensorSpace.Space centers patches frames) (i : ι) :
    ∀ᵐ y ∂domainMeasure (patches i).U, ∀ a b : Fin 4,
      BundleTwoTensorCoordinates.coefficients (frames i) (centers i) (glued centers patches frames hcover z) y a b=
        BundleAtlasL2TensorSpace.localValue centers patches frames i z y a b := by
  filter_upwards [(RiemannianPatchAE.ae_iff (patches i)).mp
      (glued_ae centers patches frames hE hcover z i),
    ae_restrict_mem (patches i).open_patch.measurableSet] with y he hy
  intro a b
  have h := congrArg (fun L => (frames i).continuousLinearMapAt ℝ _
    (L (frame (centers i) ((chartAt Domain (centers i)).symm y) a)
      (frame (centers i) ((chartAt Domain (centers i)).symm y) b))) he
  exact h.trans (BundleTwoTensorCoordinates.coefficients_lift (frames i) (centers i) _
    ((patches i).patch_target hy) (hE i hy) a b)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem unique (z : BundleAtlasL2TensorSpace.Space centers patches frames)
    {T : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x}
    (hT : ∀ i, ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (patches i).region,
      T x=localTensor centers patches frames z i x) :
    ∀ᵐ x ∂RiemannianVolume.volume, T x=glued centers patches frames hcover z x :=
  AESectionGluing.unique RiemannianVolume.volume (fun i => (patches i).region)
    (fun i => (patches i).region_open.measurableSet) hcover (localTensor centers patches frames z) hT

include hE in
theorem glued_ae_injective {z w : BundleAtlasL2TensorSpace.Space centers patches frames}
    (he : ∀ᵐ x ∂RiemannianVolume.volume,
      glued centers patches frames hcover z x=glued centers patches frames hcover w x) : z=w := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [glued_coefficients centers patches frames hE hcover z i,
    glued_coefficients centers patches frames hE hcover w i,
    (RiemannianPatchAE.ae_iff (patches i)).mp (ae_restrict_of_ae he)] with y hz hw he
  apply PiLp.ext
  intro a
  apply PiLp.ext
  intro b
  change BundleAtlasL2TensorSpace.localValue centers patches frames i z y a b=
    BundleAtlasL2TensorSpace.localValue centers patches frames i w y a b
  rw [← hz a b,← hw a b]
  dsimp only [BundleTwoTensorCoordinates.coefficients, BundleTwoTensorCoordinates.atPoint]
  rw [he]

include hE in
theorem glued_aemeasurable
    [MeasurableSpace (LocalTwoTensorMeasurable.Total (rank := rank) (E := E))]
    [BorelSpace (LocalTwoTensorMeasurable.Total (rank := rank) (E := E))]
    (z : BundleAtlasL2TensorSpace.Space centers patches frames) :
    AEMeasurable (fun x => (⟨x,glued centers patches frames hcover z x⟩ :
      LocalTwoTensorMeasurable.Total (rank := rank) (E := E))) RiemannianVolume.volume :=
  AESectionGluing.aemeasurable_glue RiemannianVolume.volume (fun i => (patches i).region)
    (fun i => (patches i).region_open.measurableSet) hcover (localTensor centers patches frames z)
    (pairwise_agreement centers patches frames hE z)
    (fun x v => (⟨x,v⟩ : LocalTwoTensorMeasurable.Total (rank := rank) (E := E)))
    (fun i => LocalTwoTensorMeasurable.lift_aemeasurable (frames i) (centers i) (patches i) (hE i)
      (Lp.aestronglyMeasurable (BundleAtlasL2TensorSpace.localValue centers patches frames i z)).aemeasurable)

include hE in
theorem skew_on_patch (z : BundleAtlasL2TensorSpace.TwoFormSpace centers patches frames) (i : ι) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (patches i).region,
      ∀ v w : TangentSpace I x,
        glued centers patches frames hcover z.val x v w= -glued centers patches frames hcover z.val x w v := by
  apply (RiemannianPatchAE.ae_iff (patches i)).mpr
  filter_upwards [glued_coefficients centers patches frames hE hcover z.val i,
    BundleAtlasL2TensorSpace.skew_ae centers patches frames z i,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y hc hs hy
  have he : glued centers patches frames hcover z.val ((chartAt Domain (centers i)).symm y)=
      -(glued centers patches frames hcover z.val ((chartAt Domain (centers i)).symm y)).flip := by
    apply BundleTwoTensorCoordinates.coefficients_injective (frames i) (centers i)
      (glued centers patches frames hcover z.val)
      (fun x => -(glued centers patches frames hcover z.val x).flip)
      ((patches i).patch_target hy) (hE i hy)
    intro a b
    change BundleTwoTensorCoordinates.coefficients (frames i) (centers i)
      (glued centers patches frames hcover z.val) y a b=
      (frames i).continuousLinearMapAt ℝ _
        (-(glued centers patches frames hcover z.val _
          (frame (centers i) ((chartAt Domain (centers i)).symm y) b)
          (frame (centers i) ((chartAt Domain (centers i)).symm y) a)))
    rw [map_neg]
    change BundleTwoTensorCoordinates.coefficients (frames i) (centers i)
      (glued centers patches frames hcover z.val) y a b=
      -BundleTwoTensorCoordinates.coefficients (frames i) (centers i)
        (glued centers patches frames hcover z.val) y b a
    rw [hc a b,hc b a]
    exact hs a b
  intro v w
  exact congrArg (fun L => L v w) he

include hE in
theorem skew_global (z : BundleAtlasL2TensorSpace.TwoFormSpace centers patches frames) :
    ∀ᵐ x ∂RiemannianVolume.volume, ∀ v w : TangentSpace I x,
      glued centers patches frames hcover z.val x v w= -glued centers patches frames hcover z.val x w v := by
  have hc : (⋃ i : ι, (patches i).region)=univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr (hcover x)
  have h := (ae_restrict_iUnion_iff _ _).mpr (skew_on_patch centers patches frames hE hcover z)
  rwa [hc,Measure.restrict_univ] at h

include hE in
theorem alternating_global (z : BundleAtlasL2TensorSpace.TwoFormSpace centers patches frames) :
    ∀ᵐ x ∂RiemannianVolume.volume, ∀ v : TangentSpace I x,
      glued centers patches frames hcover z.val x v v=0 := by
  filter_upwards [skew_global centers patches frames hE hcover z] with x hx
  intro v
  have hzero : (2 : ℝ) • glued centers patches frames hcover z.val x v v=0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr (hx v v)
  exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)

section Compact
variable [CompactSpace M]

def compactGlued (z : BundleAtlasL2TensorSpace.compactSpace (rank := rank) (E := E)) :
    ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x :=
  glued (CompactBundleCover.centers (rank := rank) (E := E)) CompactBundleCover.patches
    CompactBundleCover.frames CompactBundleCover.covers z

theorem compact_coefficients (z : BundleAtlasL2TensorSpace.compactSpace (rank := rank) (E := E))
    (i : CompactBundleCover.indices (rank := rank) (E := E)) :
    ∀ᵐ y ∂domainMeasure (CompactBundleCover.patches i).U, ∀ a b : Fin 4,
      BundleTwoTensorCoordinates.coefficients (CompactBundleCover.frames i) (CompactBundleCover.centers i)
        (compactGlued z) y a b=
        BundleAtlasL2TensorSpace.localValue CompactBundleCover.centers CompactBundleCover.patches
          CompactBundleCover.frames i z y a b :=
  glued_coefficients CompactBundleCover.centers CompactBundleCover.patches CompactBundleCover.frames
    CompactBundleCover.frame_domain CompactBundleCover.covers z i

theorem compact_skew (z : BundleAtlasL2TensorSpace.compactTwoFormSpace (rank := rank) (E := E)) :
    ∀ᵐ x ∂RiemannianVolume.volume, ∀ v w : TangentSpace I x,
      compactGlued z.val x v w= -compactGlued z.val x w v :=
  skew_global CompactBundleCover.centers CompactBundleCover.patches CompactBundleCover.frames
    CompactBundleCover.frame_domain CompactBundleCover.covers z

theorem compact_alternating (z : BundleAtlasL2TensorSpace.compactTwoFormSpace (rank := rank) (E := E)) :
    ∀ᵐ x ∂RiemannianVolume.volume, ∀ v : TangentSpace I x,
      compactGlued z.val x v v=0 :=
  alternating_global CompactBundleCover.centers CompactBundleCover.patches CompactBundleCover.frames
    CompactBundleCover.frame_domain CompactBundleCover.covers z

theorem compact_aemeasurable
    [MeasurableSpace (LocalTwoTensorMeasurable.Total (rank := rank) (E := E))]
    [BorelSpace (LocalTwoTensorMeasurable.Total (rank := rank) (E := E))]
    (z : BundleAtlasL2TensorSpace.compactSpace (rank := rank) (E := E)) :
    AEMeasurable (fun x => (⟨x,compactGlued z x⟩ :
      LocalTwoTensorMeasurable.Total (rank := rank) (E := E))) RiemannianVolume.volume :=
  glued_aemeasurable CompactBundleCover.centers CompactBundleCover.patches CompactBundleCover.frames
    CompactBundleCover.frame_domain CompactBundleCover.covers z

end Compact
end
end YangMillsUniqueness.Geometry.BundleAtlasL2TensorGluing
