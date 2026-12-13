import YangMillsUniqueness.Geometry.PrincipalGaugeSmoothRealization
import YangMillsUniqueness.Geometry.CocycleGaugeIntrinsicLimitIdentification

/-! The actual compact reference fiber metric is Frobenius in ANY
original principal cocycle frame. Arbitrary associated target sections
are allowed; no original norm-identification or target H1 premise occurs. -/
namespace YangMillsUniqueness.Geometry.CocycleOriginalFrameMetric
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

section Metric
variable {rank : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [CompactSpace M] (G : ClosedMatrixGroup rank)
  (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
local notation "Ambient" => CocycleCanonicalFrames.Ambient G c

theorem form_ambient (x : M) (u v : Ambient x) :
    CompactReferenceMetric.form (rank := rank) (E := Ambient) x u v =
      inner ℝ (show MatrixFiber rank from u) (show MatrixFiber rank from v) := by
  obtain ⟨j,hj⟩ := CompactReferenceMetric.frameCover (rank := rank) (E := Ambient) x
  rw [CompactReferenceMetric.form_in_frame (CompactPrincipalReference.orthogonal_changes G
    (CocycleCanonicalFrames.frameData G c)) j hj]
  change inner ℝ ((trivializationAt (MatrixFiber rank) Ambient j.val).continuousLinearMapAt ℝ x u)
    ((trivializationAt (MatrixFiber rank) Ambient j.val).continuousLinearMapAt ℝ x v) = _
  rw [(CocycleAdjointBundles.ambientCore G c).trivializationAt_continuousLinearMapAt hj]
  exact PrincipalFrameCocycle.conjugate_inner G
    (G.mat_mem (c.transition (c.indexAt x) (c.indexAt j.val) x)) u v

theorem form_in_original_frame (i : ι) {x : M} (hx : x ∈ c.baseSet i) (u v : Ambient x) :
    CompactReferenceMetric.form (rank := rank) (E := Ambient) x u v =
      inner ℝ (((CocycleAdjointBundles.ambientCore G c).localTriv i).continuousLinearMapAt ℝ x u)
        (((CocycleAdjointBundles.ambientCore G c).localTriv i).continuousLinearMapAt ℝ x v) := by
  rw [form_ambient G c]
  rw [(CocycleAdjointBundles.ambientCore G c).localTriv_continuousLinearMapAt hx]
  exact (PrincipalFrameCocycle.conjugate_inner G
    (G.mat_mem (c.transition (c.indexAt x) i x)) u v).symm

theorem form_difference (i : ι) {x : M} (hx : x ∈ c.baseSet i) (u v : Ambient x) :
    CompactReferenceMetric.form (rank := rank) (E := Ambient) x (u-v) (u-v) =
      ‖((CocycleAdjointBundles.ambientCore G c).localTriv i).continuousLinearMapAt ℝ x u -
        ((CocycleAdjointBundles.ambientCore G c).localTriv i).continuousLinearMapAt ℝ x v‖^2 := by
  rw [form_in_original_frame G c i hx]
  simp only [map_sub, real_inner_self_eq_norm_sq]

theorem difference_density (A B : ∀ x : M, Ambient x) (i : ι) {x : M} (hx : x ∈ c.baseSet i) :
    CompactReferenceMetric.form (rank := rank) (E := Ambient) x (A x-B x) (A x-B x) =
      ‖((CocycleAdjointBundles.ambientCore G c).localTriv i).continuousLinearMapAt ℝ x (A x) -
        ((CocycleAdjointBundles.ambientCore G c).localTriv i).continuousLinearMapAt ℝ x (B x)‖^2 :=
  form_difference G c i hx (A x) (B x)
end Metric

section Original
variable {rank : ℕ} {M Z ι : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [TopologicalSpace Z] (G : ClosedMatrixGroup rank) (proj : Z → M)
  (d : PrincipalBundleAtlas.Data (ι := ι) G proj)
local notation "c" => PrincipalBundleAtlas.cocycle G proj d
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c

theorem associatedSection_original_coordinate
    (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (i : ι) {x : M} (hx : x ∈ (c).baseSet i) :
    ((CocycleAdjointBundles.ambientCore G c).localTriv i).continuousLinearMapAt ℝ x
      (PrincipalGaugeSmoothRealization.associatedSection G proj d F x) =
      PrincipalGaugeSmoothRealization.coefficient G proj d F i x := by
  rw [PrincipalGaugeSmoothRealization.coefficient_eq G proj d F i hx,
    (CocycleAdjointBundles.ambientCore G c).localTriv_continuousLinearMapAt hx]
  change ClosedMatrixGroup.conjugate (G.mat ((c).transition ((c).indexAt x) i x))
    (G.mat (PrincipalGaugeOriginalClassification.multiplier G proj d F x)) = _
  simp only [PrincipalGaugeAutomorphism.coordinate, G.mat_mul, G.mat_inv,
    ClosedMatrixGroup.conjugate]

variable [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M]
  [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]

theorem relativeDensity_on_original_patch
    (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (hF : PrincipalGaugeSmoothRealization.Smooth G proj d F)
    (B : ∀ x : M, AmbientFiber x) (i : ι) (p : M) (s : IntrinsicMetricPatch.Patch p)
    (hE : MapsTo (chartAt Domain p).symm s.K ((c).baseSet i)) :
    ∀ᵐ y ∂domainMeasure s.U,
      CocycleGaugeIntrinsicLimitIdentification.relativeDensity G c B
        (PrincipalGaugeSmoothRealization.realization G proj d F hF) ((chartAt Domain p).symm y) =
      ‖PrincipalGaugeSmoothRealization.coefficient G proj d F i ((chartAt Domain p).symm y) -
        ((CocycleAdjointBundles.ambientCore G c).localTriv i).continuousLinearMapAt ℝ
          ((chartAt Domain p).symm y) (B ((chartAt Domain p).symm y))‖^2 := by
  filter_upwards [(RiemannianPatchAE.ae_iff s).mp
    (ae_restrict_of_ae (PrincipalGaugeSmoothRealization.representative_ae G proj d F hF)),
    ae_restrict_mem s.open_patch.measurableSet] with y he hy
  change CompactReferenceMetric.form (rank := rank) (E := AmbientFiber) _
    (CocycleProperH1Gauge.representative G c (PrincipalGaugeSmoothRealization.realization G proj d F hF) _ - B _)
    (CocycleProperH1Gauge.representative G c (PrincipalGaugeSmoothRealization.realization G proj d F hF) _ - B _) = _
  rw [he,form_difference G c i (hE (s.patch_compact hy)),
    associatedSection_original_coordinate G proj d F i (hE (s.patch_compact hy))]
/-- The given original target F0 may be rough. Smoothness is needed only
for the approximating F's actual H1 realization. -/
theorem relativeDensity_original_target_on_patch
    (F F0 : PrincipalGaugeOriginalClassification.Automorphism G proj d)
    (hF : PrincipalGaugeSmoothRealization.Smooth G proj d F)
    (i : ι) (p : M) (s : IntrinsicMetricPatch.Patch p)
    (hE : MapsTo (chartAt Domain p).symm s.K ((c).baseSet i)) :
    ∀ᵐ y ∂domainMeasure s.U,
      CocycleGaugeIntrinsicLimitIdentification.relativeDensity G c
        (PrincipalGaugeSmoothRealization.associatedSection G proj d F0)
        (PrincipalGaugeSmoothRealization.realization G proj d F hF) ((chartAt Domain p).symm y) =
      ‖PrincipalGaugeSmoothRealization.coefficient G proj d F i ((chartAt Domain p).symm y) -
        PrincipalGaugeSmoothRealization.coefficient G proj d F0 i ((chartAt Domain p).symm y)‖^2 := by
  filter_upwards [relativeDensity_on_original_patch G proj d F hF
    (PrincipalGaugeSmoothRealization.associatedSection G proj d F0) i p s hE,
    ae_restrict_mem s.open_patch.measurableSet] with y he hy
  rw [he,associatedSection_original_coordinate G proj d F0 i (hE (s.patch_compact hy))]

end Original

end
end YangMillsUniqueness.Geometry.CocycleOriginalFrameMetric
