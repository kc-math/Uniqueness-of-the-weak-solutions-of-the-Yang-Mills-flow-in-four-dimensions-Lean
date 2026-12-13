import YangMillsUniqueness.Geometry.OriginalPrincipalReference
import YangMillsUniqueness.Geometry.PrincipalReferenceOneForm
import YangMillsUniqueness.Geometry.BundleOneFormTransition

/-! The SAME original reference potential is an actual tangent one-form.
Its chart Jacobian and principal affine laws are derived, not assumed. -/
namespace YangMillsUniqueness.Geometry.OriginalPrincipalReferenceOneForm
noncomputable section
open Bundle Manifold Set Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "J" => CompactBundleCover.indices (rank := rank) (E := AmbientFiber)
local notation "partition" => CompactReferenceDerivative.partition (rank := rank) (E := AmbientFiber)
local notation "datum" => OriginalPrincipalReference.frameData G c
local notation "label" => CocycleCanonicalFrames.frameIndex G c
local notation "frames" => OriginalPrincipalReference.frame G c

def form (i : ι) (x : M) : TangentSpace I x→L[ℝ] MatrixFiber rank :=
  ∑ k : J,partition k x • PrincipalReferenceOneForm.pureForm datum (label k) i x

omit [RiemannianBundle (fun x : M=>TangentSpace I x)] in
/-- Literal specialization to the OLD canonical tangent reference. -/
theorem canonical_form (j : J) (x : M) : form G c (label j) x=
    PrincipalReferenceOneForm.form (CocycleCanonicalFrames.frameData G c) partition j x := rfl

theorem coordinates (i : ι) (p : M) {y : Domain}
    (hy : y∈SmoothBundleFrame.source (frames i) (frames i) p) (a : Fin 4) :
    form G c i ((chartAt Domain p).symm y) (frame p ((chartAt Domain p).symm y) a)=
      OriginalPrincipalReference.potential G c i p y a := by
  simp only [form,sum_apply,smul_apply,
    OriginalPrincipalReference.potential,PartitionReferenceCoefficients.weight]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : partition k ((chartAt Domain p).symm y)=0
  · simp only [hk,zero_smul]
  · have hxk := (CompactReferenceDerivative.partition_frames (rank := rank) (E := AmbientFiber)) k
      (subset_tsupport (partition k) hk)
    change (chartAt Domain p).symm y∈(frames (label k)).baseSet at hxk
    have hyt := SmoothBundleFrame.source_target (frames i) (frames i) p hy
    have hxi := (SmoothBundleFrame.source_frames (frames i) (frames i) p hy).1
    have hki : y∈SmoothBundleFrame.source (frames (label k)) (frames i) p :=
      ⟨(chartAt Domain p).symm y,⟨(chartAt Domain p).map_target hyt,hxk,hxi⟩,
        (chartAt Domain p).right_inv hyt⟩
    rw [PrincipalReferenceOneForm.pure_coordinates datum (label k) i p hki a]

/-- All chart Jacobian coefficients are retained for the SAME original frame. -/
theorem chart_covariance (i : ι) (p q : M) {y : Domain}
    (hy : y∈(ManifoldSobolevChart.transition p q).source)
    (hi : (chartAt Domain p).symm y∈(frames i).baseSet) (a : Fin 4) :
    OriginalPrincipalReference.potential G c i p y a=
      ∑ b : Fin 4,(fderiv ℝ (ManifoldSobolevChart.transition p q) y (EuclideanSpace.single a 1)) b •
        OriginalPrincipalReference.potential G c i q (ManifoldSobolevChart.transition p q y) b := by
  let x := (chartAt Domain p).symm y
  have hp : x∈(chartAt Domain p).source := (chartAt Domain p).map_target hy.1
  have hq : x∈(chartAt Domain q).source := hy.2
  have hpy : y∈SmoothBundleFrame.source (frames i) (frames i) p :=
    ⟨x,⟨hp,hi,hi⟩,(chartAt Domain p).right_inv hy.1⟩
  have hqy : ManifoldSobolevChart.transition p q y∈SmoothBundleFrame.source (frames i) (frames i) q :=
    ⟨x,⟨hq,hi,hi⟩,rfl⟩
  have he : (chartAt Domain q).symm (ManifoldSobolevChart.transition p q y)=x :=
    (chartAt Domain q).left_inv hq
  have hframe := BundleOneFormTransition.tangent_frame_expansion p q hp hq a
  rw [(chartAt Domain p).right_inv hy.1] at hframe
  rw [←coordinates G c i p hpy a,hframe,map_sum]
  simp only [map_smul]
  apply Finset.sum_congr rfl
  intro b _
  have hc := coordinates G c i q hqy b
  rw [he] at hc
  exact congrArg (fun v : MatrixFiber rank=>
    (fderiv ℝ (ManifoldSobolevChart.transition p q) y (EuclideanSpace.single a 1)) b • v) hc

/-- The full affine change law holds on actual tangent vectors, including dK. -/
theorem affine (i j : ι) (p : M) {y : Domain}
    (hy : y∈SmoothBundleFrame.source (frames i) (frames j) p)
    (v : TangentSpace I ((chartAt Domain p).symm y)) :
    form G c j ((chartAt Domain p).symm y) v=
      PrincipalReferenceOneForm.pureForm datum i j ((chartAt Domain p).symm y) v+
        ClosedMatrixGroup.conjugate ((OriginalPrincipalReference.frameData G c).transition i j ((chartAt Domain p).symm y))
          (form G c i ((chartAt Domain p).symm y) v) := by
  have hyt := SmoothBundleFrame.source_target (frames i) (frames j) p hy
  have hx := SmoothBundleFrame.source_frames (frames i) (frames j) p hy
  have hii : y∈SmoothBundleFrame.source (frames i) (frames i) p :=
    ⟨_,⟨(chartAt Domain p).map_target hyt,hx.1,hx.1⟩,(chartAt Domain p).right_inv hyt⟩
  have hjj : y∈SmoothBundleFrame.source (frames j) (frames j) p :=
    ⟨_,⟨(chartAt Domain p).map_target hyt,hx.2,hx.2⟩,(chartAt Domain p).right_inv hyt⟩
  let L := PrincipalReferenceOneForm.pureForm datum i j ((chartAt Domain p).symm y)+
    (PrincipalReferenceOneForm.conjugation ((OriginalPrincipalReference.frameData G c).transition i j ((chartAt Domain p).symm y))).comp
      (form G c i ((chartAt Domain p).symm y))
  have hb (a : Fin 4) : form G c j ((chartAt Domain p).symm y) (frame p _ a)=L (frame p _ a) := by
    change _=PrincipalReferenceOneForm.pureForm datum i j _ (frame p _ a)+
      ClosedMatrixGroup.conjugate _ (form G c i _ (frame p _ a))
    rw [coordinates G c j p hjj a,coordinates G c i p hii a,
      PrincipalReferenceOneForm.pure_coordinates datum i j p hy a]
    exact OriginalPrincipalReference.affine G c i j p hy a
  rw [BundleCotangentMetric.frame_expand (trivializationAt Domain (TangentSpace I) p)
    ((chartAt Domain p).map_target hyt) v]
  change form G c j _ (∑ a : Fin 4,_)=L (∑ a : Fin 4,_)
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (fun z : MatrixFiber rank=>
    ((trivializationAt Domain (TangentSpace I) p).continuousLinearMapAt ℝ _ v) a • z) (hb a)

end
end YangMillsUniqueness.Geometry.OriginalPrincipalReferenceOneForm
