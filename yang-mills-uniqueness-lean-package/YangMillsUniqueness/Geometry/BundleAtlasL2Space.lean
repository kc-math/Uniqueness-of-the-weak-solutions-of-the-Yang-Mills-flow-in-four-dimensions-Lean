import YangMillsUniqueness.Geometry.BundleAtlasGluing

/-!
# A concrete complete coefficient Hilbert space on the bundle atlas

Raw L2 one-form coefficients satisfy every actual chart/frame overlap
condition. The closed kernels give a complete Hilbert space without
imposing spatial H1 regularity. The genuine H1 atlas has an injective
bounded coefficient inclusion, and each actual patch restriction is a
bounded linear map on the L2 space.
-/

namespace YangMillsUniqueness.Geometry.BundleAtlasL2Space
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  {ι : Type*} [Fintype ι] (centers : ι → M) (patches : ∀ i, Patch (centers i))
  (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ i, MemTrivializationAtlas (frames i)]

abbrev Local (i : ι) : Type _ := Lp (CoefficientFiber rank) 2 (domainMeasure (patches i).U)
abbrev Keys := BundleAtlasH1Space.Keys centers patches frames
abbrev Shared (k : Keys centers patches frames) : Type _ := Lp (CoefficientFiber rank) 2 (domainMeasure k.2.2.U)

def leftMap (k : Keys centers patches frames) : Local (rank := rank) centers patches k.1 →L[ℝ] Shared centers patches frames k := by
  let o := k.2.2
  letI := o.frame_mem
  exact BundleFrameLpTransport.transport (frames k.1) o.frame o.leftWindow
    (chartAt Domain o.center).symm o.left_base o.left_frame_domain
    (Measure.restrict_mono o.left_image le_rfl)

def rightMap (k : Keys centers patches frames) : Local (rank := rank) centers patches k.2.1 →L[ℝ] Shared centers patches frames k := by
  let o := k.2.2
  letI := o.frame_mem
  exact BundleFrameLpTransport.transport (frames k.2.1) o.frame o.rightWindow
    (chartAt Domain o.center).symm o.right_base o.right_frame_domain
    (Measure.restrict_mono o.right_image le_rfl)

def compatible : Submodule ℝ (PiLp 2 (Local (rank := rank) centers patches)) :=
  CompatibleHilbertAtlas.compatible (Local (rank := rank) centers patches) (Shared centers patches frames)
  (fun k : Keys centers patches frames => k.1) (fun k => k.2.1)
  (leftMap centers patches frames) (rightMap centers patches frames)

abbrev Space : Type _ := compatible centers patches frames

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
instance completeSpace : CompleteSpace (Space centers patches frames) := by
  exact (CompatibleHilbertAtlas.compatible_isClosed (Local (rank := rank) centers patches)
    (Shared centers patches frames) (fun k : Keys centers patches frames => k.1) (fun k => k.2.1)
    (leftMap centers patches frames) (rightMap centers patches frames)).completeSpace_coe

def localValue (i : ι) : Space centers patches frames →L[ℝ] Local (rank := rank) centers patches i :=
  CompatibleHilbertAtlas.localValue _ _ _ _ _ _ i

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem norm_localValue_le (i : ι) (z : Space centers patches frames) :
    ‖localValue centers patches frames i z‖≤‖z‖ := PiLp.norm_apply_le z.val i

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem overlap (z : Space centers patches frames) (k : Keys centers patches frames) :
    leftMap centers patches frames k (localValue centers patches frames k.1 z)=
      rightMap centers patches frames k (localValue centers patches frames k.2.1 z) :=
  CompatibleHilbertAtlas.overlap _ _ _ _ _ _ z k

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem norm_sq (z : Space centers patches frames) :
    ‖z‖^2=∑ i : ι, ‖localValue centers patches frames i z‖^2 :=
  CompatibleHilbertAtlas.norm_sq _ _ _ _ _ _ z

def ambientCoefficient : BundleAtlasH1Space.Space centers patches frames →L[ℝ] PiLp 2 (Local (rank := rank) centers patches) :=
  (PiLp.continuousLinearEquiv 2 ℝ (Local (rank := rank) centers patches)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (OneFormH1Space.value (rank := rank) (patches i).U).comp
      (BundleAtlasH1Space.localValue centers patches frames i))

def coefficient : BundleAtlasH1Space.Space centers patches frames →L[ℝ] Space centers patches frames :=
  (ambientCoefficient centers patches frames).codRestrict _ (by
    intro z
    apply (CompatibleHilbertAtlas.mem_compatible_iff _ _ _ _ _ _ _).mpr
    rintro ⟨i,j,o⟩
    change o.leftMap (BundleAtlasH1Space.localValue centers patches frames i z)=
      o.rightMap (BundleAtlasH1Space.localValue centers patches frames j z)
    exact BundleAtlasH1Space.overlap centers patches frames z i j o)

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem coefficient_localValue (i : ι) (z : BundleAtlasH1Space.Space centers patches frames) :
    localValue centers patches frames i (coefficient centers patches frames z)=
      OneFormH1Space.value (patches i).U (BundleAtlasH1Space.localValue centers patches frames i z) := rfl

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem norm_coefficient_le (z : BundleAtlasH1Space.Space centers patches frames) :
    ‖coefficient centers patches frames z‖≤‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq,BundleAtlasH1Space.norm_sq]
  apply Finset.sum_le_sum
  intro i _
  rw [coefficient_localValue,OneFormH1Space.graph_norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem coefficient_injective : Function.Injective (coefficient centers patches frames) := by
  intro z w he
  apply Subtype.ext
  apply PiLp.ext
  intro i
  apply OneFormH1Space.value_injective (patches i).U (patches i).open_patch
  exact congrArg (fun a : Space centers patches frames => localValue centers patches frames i a) he

end
end YangMillsUniqueness.Geometry.BundleAtlasL2Space
