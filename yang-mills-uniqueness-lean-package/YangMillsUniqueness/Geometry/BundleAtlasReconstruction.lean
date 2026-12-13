import YangMillsUniqueness.Geometry.BundleAtlasGluing

/-!
# Geometric local H1 sections are exactly compatible atlas classes

A section with genuine local weak H1 representatives automatically
satisfies every comparison constraint. It therefore has a unique
complete-atlas representative. No extra compatibility contract is
assumed in this converse direction.
-/

namespace YangMillsUniqueness.Geometry.BundleAtlasReconstruction
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch BundleAtlasH1Space
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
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

def HasLocalH1 (A : ∀ x : M, TangentSpace I x →L[ℝ] E x) : Prop :=
  ∀ i, ∃ z : Local (rank := rank) centers patches i,
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (patches i).region,
      A x = LocalBundleH1Space.representative (frames i) (patches i) z x

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [BorelSpace M] [Fintype ι] in
theorem hasLocalH1_congr {A B : ∀ x : M, TangentSpace I x →L[ℝ] E x}
    (h : ∀ᵐ x ∂(RiemannianVolume.volume (M := M)), A x = B x)
    (hA : HasLocalH1 centers patches frames A) : HasLocalH1 centers patches frames B := by
  intro i
  obtain ⟨z, hz⟩ := hA i
  refine ⟨z, ?_⟩
  filter_upwards [ae_restrict_of_ae h, hz] with x he hx
  exact he.symm.trans hx

include hE in
omit [Fintype ι] in
theorem maps_agree (A : ∀ x : M, TangentSpace I x →L[ℝ] E x)
    (z : ∀ i, Local (rank := rank) centers patches i)
    (hA : ∀ i, ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (patches i).region,
      A x = LocalBundleH1Space.representative (frames i) (patches i) (z i) x)
    (i j : ι) (o : Overlap centers patches frames i j) : o.leftMap (z i) = o.rightMap (z j) := by
  letI := o.frame_mem
  have hl := BundleOverlapCoefficients.transport_representative_ae (frames i) o.frame o.center (centers i)
    (patches i) (hE i) o.leftWindow o.left_source o.left_agrees o.left_base o.left_frame_domain o.left_image (z i)
  have hr := BundleOverlapCoefficients.transport_representative_ae (frames j) o.frame o.center (centers j)
    (patches j) (hE j) o.rightWindow o.right_source o.right_agrees o.right_base o.right_frame_domain o.right_image (z j)
  have he : ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (BundleOverlapRegion.region o),
      LocalBundleH1Space.representative (frames i) (patches i) (z i) x =
      LocalBundleH1Space.representative (frames j) (patches j) (z j) x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (BundleOverlapRegion.region_left o) (hA i),
      ae_restrict_of_ae_restrict_of_subset (BundleOverlapRegion.region_right o) (hA j)] with x hi hj
    exact hi.symm.trans hj
  apply Lp.ext
  filter_upwards [hl, hr, (RiemannianPatchAE.ae_iff (BundleOverlapRegion.patch o)).mp he] with y hl hr he
  apply PiLp.ext
  intro a
  calc
    _ = BundleOneFormCoordinates.coefficients o.frame o.center
        (LocalBundleH1Space.representative (frames i) (patches i) (z i)) y a := hl a
    _ = BundleOneFormCoordinates.coefficients o.frame o.center
        (LocalBundleH1Space.representative (frames j) (patches j) (z j)) y a := by
      dsimp only [BundleOneFormCoordinates.coefficients]
      rw [he]
    _ = _ := (hr a).symm

def assemble (A : ∀ x : M, TangentSpace I x →L[ℝ] E x)
    (z : ∀ i, Local (rank := rank) centers patches i)
    (hA : ∀ i, ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (patches i).region,
      A x = LocalBundleH1Space.representative (frames i) (patches i) (z i) x) : Space centers patches frames := by
  refine ⟨WithLp.toLp 2 z, ?_⟩
  apply (CompatibleHilbertAtlas.mem_compatible_iff _ _ _ _ _ _ _).mpr
  intro k
  exact maps_agree centers patches frames hE A z hA k.1 k.2.1 k.2.2

theorem localValue_assemble (A : ∀ x : M, TangentSpace I x →L[ℝ] E x)
    (z : ∀ i, Local (rank := rank) centers patches i)
    (hA : ∀ i, ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (patches i).region,
      A x = LocalBundleH1Space.representative (frames i) (patches i) (z i) x) (i : ι) :
    localValue centers patches frames i (assemble centers patches frames hE A z hA) = z i := rfl

variable (hcover : ∀ x : M, ∃ i : ι, x ∈ (patches i).region)

include hE in
theorem hasLocalH1_glued (z : Space centers patches frames) :
    HasLocalH1 centers patches frames (BundleAtlasGluing.glued centers patches frames hcover z) :=
  fun i => ⟨localValue centers patches frames i z,
    BundleAtlasGluing.glued_ae centers patches frames hcover hE z i⟩

include hE in
theorem exists_unique (A : ∀ x : M, TangentSpace I x →L[ℝ] E x)
    (hA : HasLocalH1 centers patches frames A) :
    ∃! z : Space centers patches frames, ∀ᵐ x ∂(RiemannianVolume.volume (M := M)),
      A x = BundleAtlasGluing.glued centers patches frames hcover z x := by
  choose z hz using hA
  let w := assemble centers patches frames hE A z hz
  have hw : ∀ᵐ x ∂(RiemannianVolume.volume (M := M)),
      A x = BundleAtlasGluing.glued centers patches frames hcover w x :=
    BundleAtlasGluing.unique centers patches frames hcover w hz
  refine ⟨w, hw, ?_⟩
  intro v hv
  apply BundleAtlasGluing.glued_ae_injective centers patches frames hcover hE
  filter_upwards [hv, hw] with x hv hw
  exact hv.symm.trans hw

end
end YangMillsUniqueness.Geometry.BundleAtlasReconstruction
