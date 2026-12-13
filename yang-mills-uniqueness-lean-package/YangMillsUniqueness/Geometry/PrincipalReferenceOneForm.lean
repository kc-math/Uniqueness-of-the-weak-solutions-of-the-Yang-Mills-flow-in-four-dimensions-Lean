import YangMillsUniqueness.Geometry.PrincipalReferenceSmooth
import YangMillsUniqueness.Geometry.ChartVectorDerivative

/-! The principal reference potentials are components of actual tangent
one-forms. Lie membership and the full affine law hold on tangent vectors. -/

namespace YangMillsUniqueness.Geometry.PrincipalReferenceOneForm
noncomputable section
open Bundle Manifold Set Filter Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  {ι : Type*} [Fintype ι] {G : ClosedMatrixGroup rank}
  {frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)}
  [∀ k, MemTrivializationAtlas (frames k)]
  (d : PrincipalFrameCocycle.Data G frames)
  (ρ : SmoothPartitionOfUnity ι I M univ) (hρ : ρ.IsSubordinate (fun k => (frames k).baseSet))

def conjugation (Q : MatrixFiber rank) : MatrixFiber rank →L[ℝ] MatrixFiber rank :=
  ((ContinuousLinearMap.mul ℝ (MatrixFiber rank)).flip (MatrixFiber.transpose Q)).comp
    (ContinuousLinearMap.mul ℝ (MatrixFiber rank) Q)

def pureForm (k j : ι) (x : M) : TangentSpace I x →L[ℝ] MatrixFiber rank :=
  -(((ContinuousLinearMap.mul ℝ (MatrixFiber rank)).flip (MatrixFiber.transpose (d.transition k j x))).comp
    (ManifoldVectorDerivative.derivative (d.transition k j) x))

def form (j : ι) (x : M) : TangentSpace I x →L[ℝ] MatrixFiber rank :=
  ∑ k : ι, ρ k x • pureForm d k j x

omit [Fintype ι] in
theorem pure_coordinates (k j : ι) (p : M) {y : Domain}
    (hy : y ∈ SmoothBundleFrame.source (frames k) (frames j) p) (i : Fin 4) :
    pureForm d k j ((chartAt Domain p).symm y) (frame p ((chartAt Domain p).symm y) i) =
      PrincipalFrameCoordinates.potential d k j p y i := by
  have hyt := SmoothBundleFrame.source_target (frames k) (frames j) p hy
  have hx := SmoothBundleFrame.source_frames (frames k) (frames j) p hy
  have hg := ((d.smooth k j).contMDiffAt (((frames k).open_baseSet.inter (frames j).open_baseSet).mem_nhds hx)).mdifferentiableAt (by simp)
  have hd := ChartVectorDerivative.coordinate p ((chartAt Domain p).map_target hyt) hg i
  rw [(chartAt Domain p).right_inv hyt] at hd
  change -(ManifoldVectorDerivative.derivative (d.transition k j) _ (frame p _ i)*MatrixFiber.transpose (d.transition k j _)) = _
  rw [hd]
  rfl

include hρ in
theorem coordinates (j : ι) (p : M) {y : Domain}
    (hy : y ∈ SmoothBundleFrame.source (frames j) (frames j) p) (i : Fin 4) :
    form d ρ j ((chartAt Domain p).symm y) (frame p ((chartAt Domain p).symm y) i) =
      PrincipalReferenceCoefficients.potential d ρ j p y i := by
  simp only [form,sum_apply,smul_apply,
    PrincipalReferenceCoefficients.potential,PartitionReferenceCoefficients.weight]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : ρ k ((chartAt Domain p).symm y) = 0
  · simp only [hk,zero_smul]
  · have hyt := SmoothBundleFrame.source_target (frames j) (frames j) p hy
    have hxj := (SmoothBundleFrame.source_frames (frames j) (frames j) p hy).1
    have hkj : y ∈ SmoothBundleFrame.source (frames k) (frames j) p :=
      ⟨(chartAt Domain p).symm y,⟨(chartAt Domain p).map_target hyt,hρ k (subset_tsupport _ hk),hxj⟩,(chartAt Domain p).right_inv hyt⟩
    rw [pure_coordinates d k j p hkj i]

include hρ in
theorem mem_lie (j : ι) (p : M) {y : Domain}
    (hy : y ∈ SmoothBundleFrame.source (frames j) (frames j) p)
    (v : TangentSpace I ((chartAt Domain p).symm y)) :
    form d ρ j ((chartAt Domain p).symm y) v ∈ G.lie := by
  rw [BundleCotangentMetric.frame_expand (trivializationAt Domain (TangentSpace I) p)
    ((chartAt Domain p).map_target (SmoothBundleFrame.source_target (frames j) (frames j) p hy)) v,map_sum]
  apply G.lie.sum_mem
  intro a _
  rw [map_smul]
  apply G.lie.smul_mem
  rw [show BundleCoordinateGram.frame (trivializationAt Domain (TangentSpace I) p) _ a = frame p _ a from rfl,
    coordinates d ρ hρ j p hy a]
  exact PrincipalReferenceCoefficients.potential_mem_lie d ρ hρ j p hy a

include hρ in
theorem affine (j m : ι) (p : M) {y : Domain}
    (hy : y ∈ SmoothBundleFrame.source (frames j) (frames m) p)
    (v : TangentSpace I ((chartAt Domain p).symm y)) :
    form d ρ m ((chartAt Domain p).symm y) v = pureForm d j m ((chartAt Domain p).symm y) v +
      ClosedMatrixGroup.conjugate (d.transition j m ((chartAt Domain p).symm y))
        (form d ρ j ((chartAt Domain p).symm y) v) := by
  have hyt := SmoothBundleFrame.source_target (frames j) (frames m) p hy
  have hx := SmoothBundleFrame.source_frames (frames j) (frames m) p hy
  have hj : y ∈ SmoothBundleFrame.source (frames j) (frames j) p :=
    ⟨_,⟨(chartAt Domain p).map_target hyt,hx.1,hx.1⟩,(chartAt Domain p).right_inv hyt⟩
  have hm : y ∈ SmoothBundleFrame.source (frames m) (frames m) p :=
    ⟨_,⟨(chartAt Domain p).map_target hyt,hx.2,hx.2⟩,(chartAt Domain p).right_inv hyt⟩
  let L := pureForm d j m ((chartAt Domain p).symm y) +
    (conjugation (d.transition j m ((chartAt Domain p).symm y))).comp (form d ρ j ((chartAt Domain p).symm y))
  have hb (a : Fin 4) : form d ρ m ((chartAt Domain p).symm y) (frame p _ a) = L (frame p _ a) := by
    change _ = pureForm d j m _ (frame p _ a) + ClosedMatrixGroup.conjugate _ (form d ρ j _ (frame p _ a))
    rw [coordinates d ρ hρ m p hm,coordinates d ρ hρ j p hj,pure_coordinates d j m p hy]
    exact PrincipalReferenceAffine.affine d ρ hρ j m p hy a
  have he : form d ρ m ((chartAt Domain p).symm y) = L := by
    ext w
    rw [BundleCotangentMetric.frame_expand (trivializationAt Domain (TangentSpace I) p) ((chartAt Domain p).map_target hyt) w]
    simp only [map_sum,map_smul]
    apply Finset.sum_congr rfl
    intro a _
    exact congrArg (fun Z : MatrixFiber rank =>
      ((trivializationAt Domain (TangentSpace I) p).continuousLinearMapAt ℝ _ w) a • Z) (hb a)
  exact congrArg (fun T : TangentSpace I ((chartAt Domain p).symm y) →L[ℝ] MatrixFiber rank => T v) he

end
end YangMillsUniqueness.Geometry.PrincipalReferenceOneForm
