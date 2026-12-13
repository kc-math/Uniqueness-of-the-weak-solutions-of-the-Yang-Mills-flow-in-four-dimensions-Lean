import YangMillsUniqueness.Geometry.BundleAtlasL2TensorGluing

/-! Actual local L2 coefficients of a global bundle two-tensor satisfy
all chart/frame overlap constraints. They reconstruct one and only one
complete atlas class. Compatibility is a conclusion of the global tensor
identification, rather than an additional analytic contract. -/

namespace YangMillsUniqueness.Geometry.BundleAtlasL2TensorReconstruction
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  {ι : Type*} [Fintype ι] (centers : ι → M) (patches : ∀ i, Patch (centers i))
  (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ i, MemTrivializationAtlas (frames i)]
  (hE : ∀ i, MapsTo (chartAt Domain (centers i)).symm (patches i).U (frames i).baseSet)

abbrev Tensor := ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x

def Represents (B : Tensor (E := E)) (F : ∀ i, BundleAtlasL2TensorSpace.Local (rank := rank) centers patches i) : Prop :=
  ∀ i, ∀ᵐ y ∂domainMeasure (patches i).U, ∀ a b : Fin 4,
    BundleTwoTensorCoordinates.coefficients (frames i) (centers i) B y a b=F i y a b

include hE in
omit [Fintype ι] in
theorem local_representation (B : Tensor (E := E))
    (F : ∀ i, BundleAtlasL2TensorSpace.Local (rank := rank) centers patches i)
    (hF : Represents centers patches frames B F) (i : ι) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (patches i).region,
      B x=BundleTwoTensorCoordinates.lift (frames i) (centers i) (fun y a b => F i y a b) x := by
  apply (RiemannianPatchAE.ae_iff (patches i)).mpr
  filter_upwards [hF i,ae_restrict_mem (patches i).open_patch.measurableSet] with y hc hy
  apply BundleTwoTensorCoordinates.coefficients_injective (frames i) (centers i) _ _
    ((patches i).patch_target hy) (hE i hy)
  intro a b
  rw [hc a b,BundleTwoTensorCoordinates.coefficients_lift (frames i) (centers i) _
    ((patches i).patch_target hy) (hE i hy)]

include hE in
omit [Fintype ι] in
theorem maps_agree (B : Tensor (E := E))
    (F : ∀ i, BundleAtlasL2TensorSpace.Local (rank := rank) centers patches i)
    (hF : Represents centers patches frames B F) (i j : ι)
    (o : BundleAtlasH1Space.Overlap centers patches frames i j) :
    BundleAtlasL2TensorSpace.leftMap centers patches frames ⟨i,j,o⟩ (F i)=
      BundleAtlasL2TensorSpace.rightMap centers patches frames ⟨i,j,o⟩ (F j) := by
  letI := o.frame_mem
  have hl := BundleTwoTensorLpTransport.transport_lift_ae (frames i) o.frame
    (BundleOverlapWeakH1.leftWindow2 o) o.center (centers i) (patches i) (hE i)
    o.left_source o.left_agrees o.left_base o.left_frame_domain o.left_image (F i)
  have hr := BundleTwoTensorLpTransport.transport_lift_ae (frames j) o.frame
    (BundleOverlapWeakH1.rightWindow2 o) o.center (centers j) (patches j) (hE j)
    o.right_source o.right_agrees o.right_base o.right_frame_domain o.right_image (F j)
  have ha := local_representation centers patches frames hE B F hF
  have he : ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (BundleOverlapRegion.region o),
      BundleTwoTensorCoordinates.lift (frames i) (centers i) (fun y a b => F i y a b) x=
        BundleTwoTensorCoordinates.lift (frames j) (centers j) (fun y a b => F j y a b) x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (BundleOverlapRegion.region_left o) (ha i),
      ae_restrict_of_ae_restrict_of_subset (BundleOverlapRegion.region_right o) (ha j)] with x hi hj
    exact hi.symm.trans hj
  apply Lp.ext
  filter_upwards [hl,hr,(RiemannianPatchAE.ae_iff (BundleOverlapRegion.patch o)).mp he] with y hl hr he
  apply PiLp.ext
  intro a
  apply PiLp.ext
  intro b
  calc
    _ = BundleTwoTensorCoordinates.coefficients o.frame o.center
        (BundleTwoTensorCoordinates.lift (frames i) (centers i) (fun y a b => F i y a b)) y a b := hl a b
    _ = BundleTwoTensorCoordinates.coefficients o.frame o.center
        (BundleTwoTensorCoordinates.lift (frames j) (centers j) (fun y a b => F j y a b)) y a b := by
      simp only [BundleTwoTensorCoordinates.coefficients,BundleTwoTensorCoordinates.atPoint]
      rw [he]
    _ = _ := (hr a b).symm

def assemble (B : Tensor (E := E))
    (F : ∀ i, BundleAtlasL2TensorSpace.Local (rank := rank) centers patches i)
    (hF : Represents centers patches frames B F) : BundleAtlasL2TensorSpace.Space centers patches frames := by
  refine ⟨WithLp.toLp 2 F,?_⟩
  apply (CompatibleHilbertAtlas.mem_compatible_iff _ _ _ _ _ _ _).mpr
  intro k
  exact maps_agree centers patches frames hE B F hF k.1 k.2.1 k.2.2

theorem localValue_assemble (B : Tensor (E := E))
    (F : ∀ i, BundleAtlasL2TensorSpace.Local (rank := rank) centers patches i)
    (hF : Represents centers patches frames B F) (i : ι) :
    BundleAtlasL2TensorSpace.localValue centers patches frames i (assemble centers patches frames hE B F hF)=F i := rfl

variable (hcover : ∀ x : M, ∃ i : ι, x∈(patches i).region)

theorem assemble_represents (B : Tensor (E := E))
    (F : ∀ i, BundleAtlasL2TensorSpace.Local (rank := rank) centers patches i)
    (hF : Represents centers patches frames B F) :
    ∀ᵐ x ∂RiemannianVolume.volume, B x=
      BundleAtlasL2TensorGluing.glued centers patches frames hcover (assemble centers patches frames hE B F hF) x :=
  BundleAtlasL2TensorGluing.unique centers patches frames hcover
    (assemble centers patches frames hE B F hF) (local_representation centers patches frames hE B F hF)

include hE in
theorem exists_unique (B : Tensor (E := E))
    (hB : ∃ F : ∀ i, BundleAtlasL2TensorSpace.Local (rank := rank) centers patches i,
      Represents centers patches frames B F) :
    ∃! z : BundleAtlasL2TensorSpace.Space centers patches frames,
      ∀ᵐ x ∂RiemannianVolume.volume, B x=BundleAtlasL2TensorGluing.glued centers patches frames hcover z x := by
  obtain ⟨F,hF⟩ := hB
  refine ⟨assemble centers patches frames hE B F hF,
    assemble_represents centers patches frames hE hcover B F hF,?_⟩
  intro z hz
  apply BundleAtlasL2TensorGluing.glued_ae_injective centers patches frames hE hcover
  filter_upwards [hz,assemble_represents centers patches frames hE hcover B F hF] with x hz ha
  exact hz.symm.trans ha

end
end YangMillsUniqueness.Geometry.BundleAtlasL2TensorReconstruction
