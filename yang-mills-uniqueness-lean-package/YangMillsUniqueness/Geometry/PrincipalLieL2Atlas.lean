import YangMillsUniqueness.Geometry.CompactBundleL2Space
import YangMillsUniqueness.Geometry.PrincipalLieH1Atlas

/-! The actual proper-group Lie-valued subspace of the global L2 atlas.
Closed projection kernels give a complete coefficient space without any
spatial H1 premise. Its local constraint is equivalent to membership of
the genuine glued global form in the intrinsic Lie fibers AE. Existing
Lie H1 data embed injectively and boundedly into this larger L2 space. -/

namespace YangMillsUniqueness.Geometry.PrincipalLieL2Atlas
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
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

abbrev Atlas := CompactBundleL2Space.Space (rank := rank) (E := E)
abbrev Index := CompactBundleL2Space.Index (rank := rank) (E := E)

def constraint (j : Index (rank := rank) (E := E)) : Atlas (rank := rank) (E := E) →L[ℝ]
    Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches j).U) :=
  ((OpenWeakGradientSubspace.project (CompactBundleCover.patches j).U G.lie)-
      ContinuousLinearMap.id ℝ _).comp (CompactBundleL2Space.localValue j)

def space : Submodule ℝ (Atlas (rank := rank) (E := E)) :=
  ⨅ j : Index (rank := rank) (E := E), LinearMap.ker (constraint G j).toLinearMap

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem mem_iff (z : Atlas (rank := rank) (E := E)) : z ∈ space G ↔ ∀ j : Index (rank := rank) (E := E),
    ∀ᵐ y ∂domainMeasure (CompactBundleCover.patches j).U, ∀ a : Fin 4,
      CompactBundleL2Space.localValue j z y a ∈ G.lie := by
  simp only [space,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe,constraint,ContinuousLinearMap.comp_apply,
    sub_apply,ContinuousLinearMap.id_apply,sub_eq_zero,
    OpenWeakGradientSubspace.project_eq_iff]

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem isClosed : IsClosed (space (E := E) G : Set (Atlas (rank := rank) (E := E))) := by
  simp only [space,Submodule.coe_iInf]
  exact isClosed_iInter fun j => ContinuousLinearMap.isClosed_ker (constraint G j)

instance complete : CompleteSpace (space (E := E) G) := (isClosed G).completeSpace_coe

def h1Coefficient : PrincipalLieH1Atlas.space (E := E) G →L[ℝ] space (E := E) G :=
  ((CompactBundleL2Space.coefficient (rank := rank) (E := E)).comp
    (PrincipalLieH1Atlas.space (E := E) G).subtypeL).codRestrict _ (by
      intro z
      apply (mem_iff G _).mpr
      exact (PrincipalLieH1Atlas.mem_iff G z.val).mp z.property)

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem h1Coefficient_injective : Function.Injective (h1Coefficient (E := E) G) := by
  intro z w h
  apply Subtype.ext
  apply CompactBundleL2Space.coefficient_injective
  exact congrArg (fun a : space (E := E) G => a.val) h

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem norm_h1Coefficient_le (z : PrincipalLieH1Atlas.space (E := E) G) : ‖h1Coefficient G z‖≤‖z‖ :=
  CompactBundleL2Space.norm_coefficient_le z.val

def representative (z : space (E := E) G) (x : M) : TangentSpace I x →L[ℝ] E x :=
  CompactBundleL2Space.representative z.val x

theorem representative_coefficients (z : space (E := E) G) (j : Index (rank := rank) (E := E)) :
    ∀ᵐ y ∂domainMeasure (CompactBundleCover.patches j).U, ∀ a : Fin 4,
      BundleOneFormCoordinates.coefficients (CompactBundleCover.frames j) (CompactBundleCover.centers j)
        (representative G z) y a=CompactBundleL2Space.localValue j z.val y a :=
  CompactBundleL2Space.representative_coefficients z.val j

theorem representative_ae_injective {z w : space (E := E) G}
    (he : ∀ᵐ x ∂RiemannianVolume.volume, representative G z x=representative G w x) : z=w :=
  Subtype.ext (CompactBundleL2Space.representative_ae_injective he)

variable (d : PrincipalFrameCocycle.Data G (CompactBundleCover.frames (rank := rank) (E := E)))

include d in
theorem representative_mem_on_patch (z : space (E := E) G) (j : Index (rank := rank) (E := E)) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (CompactBundleCover.patches j).region,
      ∀ v : TangentSpace I x, representative G z x v ∈ AdjointLieFiber.fiber (E := E) G x := by
  apply (RiemannianPatchAE.ae_iff (CompactBundleCover.patches j)).mpr
  have ha := BundleAtlasL2Gluing.glued_ae (CompactBundleCover.centers (rank := rank) (E := E))
    CompactBundleCover.patches CompactBundleCover.frames CompactBundleCover.frame_domain CompactBundleCover.covers z.val j
  filter_upwards [(RiemannianPatchAE.ae_iff (CompactBundleCover.patches j)).mp ha,
    (mem_iff G z.val).mp z.property j,
    ae_restrict_mem (CompactBundleCover.patches j).open_patch.measurableSet] with y ha hz hy
  intro v
  have hj := CompactBundleCover.frame_domain j hy
  apply (AdjointLieFiber.mem_iff G d j hj _).mpr
  change representative G z _=_ at ha
  rw [ha]
  simp only [BundleAtlasL2Gluing.localSection,BundleOneFormCoordinates.lift,ContinuousLinearMap.comp_apply]
  rw [(CompactBundleCover.frames j).continuousLinearMapAt_symmL hj,
    (chartAt Domain (CompactBundleCover.centers j)).right_inv ((CompactBundleCover.patches j).patch_target hy)]
  simp only [BundleCotangentMetric.form_apply]
  exact G.lie.sum_mem (fun a _ => G.lie.smul_mem _ (hz a))

include d in
theorem representative_mem (z : space (E := E) G) :
    ∀ᵐ x ∂RiemannianVolume.volume, ∀ v : TangentSpace I x,
      representative G z x v ∈ AdjointLieFiber.fiber (E := E) G x := by
  have hcover : (⋃ j : Index (rank := rank) (E := E), (CompactBundleCover.patches j).region)=univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr (CompactBundleCover.covers (rank := rank) (E := E) x)
  have h := (ae_restrict_iUnion_iff _ _).mpr (representative_mem_on_patch G d z)
  rwa [hcover,Measure.restrict_univ] at h

include d in
theorem mem_of_global (z : Atlas (rank := rank) (E := E))
    (hz : ∀ᵐ x ∂RiemannianVolume.volume, ∀ v : TangentSpace I x,
      CompactBundleL2Space.representative z x v ∈ AdjointLieFiber.fiber (E := E) G x) : z ∈ space G := by
  apply (mem_iff G z).mpr
  intro j
  filter_upwards [(RiemannianPatchAE.ae_iff (CompactBundleCover.patches j)).mp (ae_restrict_of_ae hz),
    CompactBundleL2Space.representative_coefficients z j,
    ae_restrict_mem (CompactBundleCover.patches j).open_patch.measurableSet] with y hz hc hy
  intro i
  have hf := (AdjointLieFiber.mem_iff G d j (CompactBundleCover.frame_domain j hy) _).mp
    (hz (frame (CompactBundleCover.centers j) _ i))
  change BundleOneFormCoordinates.coefficients (CompactBundleCover.frames j) (CompactBundleCover.centers j)
    (CompactBundleL2Space.representative z) y i ∈ G.lie at hf
  rw [hc i] at hf
  exact hf

include d in
theorem mem_iff_global (z : Atlas (rank := rank) (E := E)) : z ∈ space G ↔
    ∀ᵐ x ∂RiemannianVolume.volume, ∀ v : TangentSpace I x,
      CompactBundleL2Space.representative z x v ∈ AdjointLieFiber.fiber (E := E) G x :=
  ⟨fun hz => representative_mem G d ⟨z,hz⟩,mem_of_global G d z⟩

end
end YangMillsUniqueness.Geometry.PrincipalLieL2Atlas
