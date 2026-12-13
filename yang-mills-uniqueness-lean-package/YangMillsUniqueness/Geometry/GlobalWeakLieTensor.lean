import YangMillsUniqueness.Geometry.PrincipalLieH1Atlas
import YangMillsUniqueness.Geometry.CompactIntrinsicEnergy

/-! Global weak adjoint one-forms and their full reference derivative
take values in the actual Lie fiber submodule, for all tangent vectors
outside one volume-null set. No smooth approximation premise is used. -/

namespace YangMillsUniqueness.Geometry.GlobalWeakLieTensor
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
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (G : ClosedMatrixGroup rank)
  (d : PrincipalFrameCocycle.Data G (CompactBundleCover.frames (rank := rank) (E := E)))

include d in
omit [T2Space M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem one_on_patch (z : PrincipalLieH1Atlas.space (E := E) G)
    (j : CompactBundleCover.indices (rank := rank) (E := E)) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (CompactBundleCover.patches j).region,
      ∀ v : TangentSpace I x, CompactIntrinsicEnergy.oneForm z.val x v ∈ AdjointLieFiber.fiber (E := E) G x := by
  apply (RiemannianPatchAE.ae_iff (CompactBundleCover.patches j)).mpr
  have ha := BundleAtlasGluing.glued_ae (CompactBundleCover.centers (rank := rank) (E := E))
    CompactBundleCover.patches CompactBundleCover.frames CompactBundleCover.covers CompactBundleCover.frame_domain z.val j
  filter_upwards [(RiemannianPatchAE.ae_iff (CompactBundleCover.patches j)).mp ha,
    (PrincipalLieH1Atlas.mem_iff G z.val).mp z.property j,
    ae_restrict_mem (CompactBundleCover.patches j).open_patch.measurableSet] with y ha hz hy
  intro v
  have hj := CompactBundleCover.frame_domain j hy
  apply (AdjointLieFiber.mem_iff G d j hj _).mpr
  change CompactIntrinsicEnergy.oneForm z.val _ = _ at ha
  rw [ha]
  simp only [BundleAtlasAEAgreement.localSection,LocalBundleH1Space.representative,
    BundleOneFormCoordinates.lift,ContinuousLinearMap.comp_apply]
  rw [(CompactBundleCover.frames j).continuousLinearMapAt_symmL hj,
    (chartAt Domain (CompactBundleCover.centers j)).right_inv ((CompactBundleCover.patches j).patch_target hy)]
  simp only [BundleCotangentMetric.form_apply]
  exact G.lie.sum_mem (fun a _ => G.lie.smul_mem _ (hz a))

include d in
theorem tensor_on_patch (z : PrincipalLieH1Atlas.space (E := E) G)
    (j : CompactBundleCover.indices (rank := rank) (E := E)) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (CompactBundleCover.patches j).region,
      ∀ v w : TangentSpace I x, CompactWeakReferenceTensor.tensor z.val x v w ∈ AdjointLieFiber.fiber (E := E) G x := by
  apply (RiemannianPatchAE.ae_iff (CompactBundleCover.patches j)).mpr
  have hb := CompactWeakReferenceTensor.local_realization z.val j
  filter_upwards [(RiemannianPatchAE.ae_iff (CompactBundleCover.patches j)).mp hb,
    PrincipalLieH1Atlas.covariant_mem G d z j,
    ae_restrict_mem (CompactBundleCover.patches j).open_patch.measurableSet] with y hb hz hy
  intro v w
  have hj := CompactBundleCover.frame_domain j hy
  apply (AdjointLieFiber.mem_iff G d j hj _).mpr
  rw [hb]
  simp only [LocalWeakReferenceTensor.representative]
  rw [BundleTwoTensorCoordinates.target_coordinates (CompactBundleCover.frames j) (CompactBundleCover.centers j) _ hj,
    (chartAt Domain (CompactBundleCover.centers j)).right_inv ((CompactBundleCover.patches j).patch_target hy)]
  simp only [BundleCotangentMetric.tensor_apply,BundleCotangentMetric.form_apply]
  exact G.lie.sum_mem (fun a _ => G.lie.smul_mem _ (G.lie.sum_mem (fun i _ => G.lie.smul_mem _ (hz a i))))

include d in
omit [T2Space M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem one_mem (z : PrincipalLieH1Atlas.space (E := E) G) :
    ∀ᵐ x ∂RiemannianVolume.volume, ∀ v : TangentSpace I x,
      CompactIntrinsicEnergy.oneForm z.val x v ∈ AdjointLieFiber.fiber (E := E) G x := by
  have hcover : (⋃ j : CompactBundleCover.indices (rank := rank) (E := E), (CompactBundleCover.patches j).region) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr (CompactBundleCover.covers (rank := rank) (E := E) x)
  have h := (ae_restrict_iUnion_iff _ _).mpr (one_on_patch G d z)
  rwa [hcover,Measure.restrict_univ] at h

include d in
theorem tensor_mem (z : PrincipalLieH1Atlas.space (E := E) G) :
    ∀ᵐ x ∂RiemannianVolume.volume, ∀ v w : TangentSpace I x,
      CompactWeakReferenceTensor.tensor z.val x v w ∈ AdjointLieFiber.fiber (E := E) G x := by
  have hcover : (⋃ j : CompactBundleCover.indices (rank := rank) (E := E), (CompactBundleCover.patches j).region) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr (CompactBundleCover.covers (rank := rank) (E := E) x)
  have h := (ae_restrict_iUnion_iff _ _).mpr (tensor_on_patch G d z)
  rwa [hcover,Measure.restrict_univ] at h

end
end YangMillsUniqueness.Geometry.GlobalWeakLieTensor
