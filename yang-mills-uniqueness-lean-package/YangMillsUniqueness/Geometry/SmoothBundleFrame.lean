import YangMillsUniqueness.Spatial.SmoothOneFormMultiplier
import YangMillsUniqueness.Geometry.BundleOverlapCoefficients
import YangMillsUniqueness.Geometry.RiemannianPatchAE

/-!
# Genuine smooth bundle-frame independence on a fixed spatial patch

The neighborhood, smooth operator fields, inverse fields and all compact
bounds are obtained from the actual bundle trivializations. The weak H1
spaces are continuously linearly equivalent and reconstruct the same
actual bundle one-form AE. No isometry of arbitrary frames is assumed.
-/

namespace YangMillsUniqueness.Geometry.SmoothBundleFrame
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (e f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [MemTrivializationAtlas e] [MemTrivializationAtlas f] (p : M)

def source : Set Domain := chartAt Domain p '' ((chartAt Domain p).source ∩ (e.baseSet ∩ f.baseSet))

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [∀ x, NormedSpace ℝ (E x)] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  [∀ x, NormedAddCommGroup (E x)] [FiberBundle (MatrixFiber rank) E]
  [MemTrivializationAtlas e] [MemTrivializationAtlas f] in
theorem source_open : IsOpen (source e f p) := (chartAt Domain p).isOpen_image_of_subset_source
  ((chartAt Domain p).open_source.inter (e.open_baseSet.inter f.open_baseSet)) inter_subset_left

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [∀ x, NormedSpace ℝ (E x)] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  [∀ x, NormedAddCommGroup (E x)] [FiberBundle (MatrixFiber rank) E]
  [MemTrivializationAtlas e] [MemTrivializationAtlas f] in
theorem source_target : source e f p ⊆ (chartAt Domain p).target := by
  rintro _ ⟨x, hx, rfl⟩
  exact (chartAt Domain p).map_source hx.1

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [∀ x, NormedSpace ℝ (E x)] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  [∀ x, NormedAddCommGroup (E x)] [FiberBundle (MatrixFiber rank) E]
  [MemTrivializationAtlas e] [MemTrivializationAtlas f] in
theorem source_frames : MapsTo (chartAt Domain p).symm (source e f p) (e.baseSet ∩ f.baseSet) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [(chartAt Domain p).left_inv hx.1]
  exact hx.2

def field (y : Domain) : MatrixFiber rank →L[ℝ] MatrixFiber rank :=
  e.coordChangeL ℝ f ((chartAt Domain p).symm y)
def inverseField (y : Domain) : MatrixFiber rank →L[ℝ] MatrixFiber rank :=
  (e.coordChangeL ℝ f ((chartAt Domain p).symm y)).symm

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem field_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (field e f p) (source e f p) := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact (contMDiffOn_coordChangeL e f).comp
    ((contMDiffOn_chart_symm (x := p)).mono (source_target e f p)) (source_frames e f p)

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem inverseField_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (inverseField e f p) (source e f p) := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact (contMDiffOn_symm_coordChangeL e f).comp
    ((contMDiffOn_chart_symm (x := p)).mono (source_target e f p)) (source_frames e f p)

variable (s : Patch p) (hK : MapsTo (chartAt Domain p).symm s.K (e.baseSet ∩ f.baseSet))

def window : NonlinearChartMeasure.Window where
  chart := OpenPartialHomeomorph.ofSet (source e f p) (source_open e f p)
  smooth := contDiffOn_id
  inverse_smooth := contDiffOn_id
  K := s.K
  compact := s.compact
  nonempty := s.nonempty
  compact_source := fun y hy => ⟨(chartAt Domain p).symm y,
    ⟨(chartAt Domain p).map_target (s.compact_target hy), hK hy⟩, (chartAt Domain p).right_inv (s.compact_target hy)⟩
  U := s.U
  open_patch := s.open_patch
  patch_compact := s.patch_compact

def equivalence : OneFormH1Space.Space (rank := rank) s.U ≃L[ℝ] OneFormH1Space.Space (rank := rank) s.U :=
  SmoothOneFormMultiplier.equivalence (window e f p s hK) (field e f p) (field_smooth e f p)
    (inverseField e f p) (inverseField_smooth e f p)
    (fun _ _ _ => ContinuousLinearEquiv.symm_apply_apply _ _)
    (fun _ _ _ => ContinuousLinearEquiv.apply_symm_apply _ _)

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem value_ae (z : OneFormH1Space.Space (rank := rank) s.U) :
    ∀ᵐ y ∂domainMeasure s.U, ∀ a : Fin 4,
      OneFormH1Space.value s.U (equivalence e f p s hK z) y a =
        field e f p y (OneFormH1Space.value s.U z y a) :=
  SmoothOneFormMultiplier.valueL_ae (window e f p s hK) (field e f p) (field_smooth e f p) _

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem derivative_ae (z : OneFormH1Space.Space (rank := rank) s.U) :
    ∀ᵐ y ∂domainMeasure s.U, ∀ a i : Fin 4,
      OneFormH1Space.derivative s.U (equivalence e f p s hK z) y a i =
        field e f p y (OneFormH1Space.derivative s.U z y a i) +
        SmoothOperatorWeakProduct.derivative (field e f p) y i (OneFormH1Space.value s.U z y a) :=
  SmoothOneFormMultiplier.derivativeL_ae (window e f p s hK) (field e f p) (field_smooth e f p) z

theorem representative_ae (z : OneFormH1Space.Space (rank := rank) s.U) :
    ∀ᵐ y ∂domainMeasure s.U,
      LocalBundleH1Space.representative f s (equivalence e f p s hK z) ((chartAt Domain p).symm y) =
      LocalBundleH1Space.representative e s z ((chartAt Domain p).symm y) := by
  have he : MapsTo (chartAt Domain p).symm s.U e.baseSet := fun y hy => (hK (s.patch_compact hy)).1
  have hf : MapsTo (chartAt Domain p).symm s.U f.baseSet := fun y hy => (hK (s.patch_compact hy)).2
  filter_upwards [value_ae e f p s hK z, ae_restrict_mem s.open_patch.measurableSet] with y hv hy
  apply BundleOverlapCoefficients.coefficients_injective f p _ _ (s.patch_target hy) (hf hy)
  intro a
  rw [LocalBundleH1Space.coefficients_representative f s hf _ hy a, hv a]
  rw [← LocalBundleH1Space.coefficients_representative e s he z hy a]
  exact BundleFrameLpTransport.frame_coordinate e f (hK (s.patch_compact hy)) _

end
end YangMillsUniqueness.Geometry.SmoothBundleFrame
