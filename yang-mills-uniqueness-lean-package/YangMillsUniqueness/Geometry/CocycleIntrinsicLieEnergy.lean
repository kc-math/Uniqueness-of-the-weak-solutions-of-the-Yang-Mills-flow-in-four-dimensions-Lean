import YangMillsUniqueness.Geometry.CocycleWeakLieRealization

/-! The inherited complete energy is exactly the single intrinsic
Frobenius energy of the actual Lie-bundle-valued weak fields. The derived
ambient fiber metric restricts to the genuine Lie-fiber inner product. -/

namespace YangMillsUniqueness.Geometry.CocycleIntrinsicLieEnergy
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M] [CompactSpace M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

theorem form_embed (x : M) (u v : (CocycleAdjointBundles.lieCore G c).Fiber x) :
    CompactReferenceMetric.form (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) x
      (CocycleAdjointBundles.embed G c x u) (CocycleAdjointBundles.embed G c x v) =
      inner ℝ (show G.lie from u) (show G.lie from v) := by
  let j := AdjointLieFiber.index (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) x
  have hj := AdjointLieFiber.index_mem (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) x
  rw [CompactReferenceMetric.form_in_frame (CompactPrincipalReference.orthogonal_changes G
    (CocycleCanonicalFrames.frameData G c)) j hj]
  change inner ℝ
    ((trivializationAt (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G c) j.val).continuousLinearMapAt ℝ x (CocycleAdjointBundles.embed G c x u))
    ((trivializationAt (MatrixFiber rank) (CocycleCanonicalFrames.Ambient G c) j.val).continuousLinearMapAt ℝ x (CocycleAdjointBundles.embed G c x v)) = _
  rw [(CocycleAdjointBundles.ambientCore G c).trivializationAt_continuousLinearMapAt hj]
  exact PrincipalFrameCocycle.conjugate_inner G (G.mat_mem (c.transition (c.indexAt x) (c.indexAt j.val) x))
    (show G.lie from u) (show G.lie from v)

variable [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]

def density (z : CocycleWeakLieRealization.Space G c) (x : M) : ℝ :=
  (∑ a : Fin 4, ‖CocycleWeakLieRealization.oneForm G c z x (orthonormalFrame x a)‖ ^ 2) +
    ∑ a : Fin 4, ∑ b : Fin 4, ‖CocycleWeakLieRealization.tensor G c z x (orthonormalFrame x a) (orthonormalFrame x b)‖ ^ 2

theorem density_ae (z : CocycleWeakLieRealization.Space G c) :
    CompactIntrinsicEnergy.density z.val =ᵐ[RiemannianVolume.volume] density G c z := by
  filter_upwards [CocycleWeakLieRealization.oneForm_embedding G c z,
    CocycleWeakLieRealization.tensor_embedding G c z] with x hA hD
  simp only [CompactIntrinsicEnergy.density,CompactReferenceMetric.oneDensity,CompactReferenceMetric.tensorDensity,density]
  simp_rw [← hA,← hD,form_embed G c,real_inner_self_eq_norm_sq]

theorem integrable (z : CocycleWeakLieRealization.Space G c) : Integrable (density G c z) RiemannianVolume.volume :=
  (CompactIntrinsicEnergy.integrable (CompactPrincipalReference.orthogonal_changes G (CocycleCanonicalFrames.frameData G c)) z.val).congr
    (density_ae G c z)

theorem energy_eq_integral (z : CocycleWeakLieRealization.Space G c) :
    CocycleWeakLieRealization.energy G c z = ∫ x, density G c z x ∂RiemannianVolume.volume :=
  integral_congr_ae (density_ae G c z)

end
end YangMillsUniqueness.Geometry.CocycleIntrinsicLieEnergy
