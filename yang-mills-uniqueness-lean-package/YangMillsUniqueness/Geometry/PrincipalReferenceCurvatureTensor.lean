import YangMillsUniqueness.Geometry.PrincipalReferenceChartCurvature
import YangMillsUniqueness.Geometry.BundleTwoTensorTransition

/-! Genuine bundle tensors underlying the smooth reference curvature.
Both spatial chart and principal frame changes give the same tensor on
their actual overlap domains. -/

namespace YangMillsUniqueness.Geometry.PrincipalReferenceCurvatureTensor
noncomputable section
open Bundle Manifold Set Filter Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open ManifoldSobolevChart PrincipalReferenceCurvature
open scoped Bundle ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  {ι : Type*} [Fintype ι] {G : ClosedMatrixGroup rank}
  {frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)}
  [∀ i, MemTrivializationAtlas (frames i)]
  (d : PrincipalFrameCocycle.Data G frames)
  (ρ : SmoothPartitionOfUnity ι I M univ) (hρ : ρ.IsSubordinate (fun k => (frames k).baseSet))

def localTensor (j : ι) (p : M) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x :=
  BundleTwoTensorCoordinates.lift (frames j) p (curvature d ρ j p) x

theorem coefficients_local (j : ι) (p : M) {y : Domain} (hy : y∈(chartAt Domain p).target)
    (hE : (chartAt Domain p).symm y∈(frames j).baseSet) (a b : Fin 4) :
    BundleTwoTensorCoordinates.coefficients (frames j) p (localTensor d ρ j p) y a b=
      curvature d ρ j p y a b :=
  BundleTwoTensorCoordinates.coefficients_lift (frames j) p (curvature d ρ j p) hy hE a b

include hρ in
theorem frame_independent (j m : ι) (p : M) {y : Domain}
    (hy : y∈SmoothBundleFrame.source (frames j) (frames m) p) :
    localTensor d ρ j p ((chartAt Domain p).symm y)=localTensor d ρ m p ((chartAt Domain p).symm y) := by
  have ht := SmoothBundleFrame.source_target (frames j) (frames m) p hy
  have hf := SmoothBundleFrame.source_frames (frames j) (frames m) p hy
  apply BundleTwoTensorCoordinates.coefficients_injective (frames m) p _ _ ht hf.2
  intro a b
  have hc := BundleTwoTensorCoordinates.frame_coordinates (frames m) (frames j) p
    (localTensor d ρ j p) hf.symm a b
  rw [coefficients_local d ρ j p ht hf.1 a b] at hc
  calc
    _ = (frames j).coordChangeL ℝ (frames m) ((chartAt Domain p).symm y) (curvature d ρ j p y a b) := hc.symm
    _ = ClosedMatrixGroup.conjugate (PrincipalFrameCoordinates.coordinate d j m p y)
        (curvature d ρ j p y a b) := d.action j m _ hf _
    _ = curvature d ρ m p y a b := (frame_covariance d ρ hρ j m p hy a b).symm
    _ = _ := (coefficients_local d ρ m p ht hf.2 a b).symm

include hρ in
theorem chart_independent (j : ι) (p q : M) {y : Domain} (hy : y∈(transition p q).source)
    (hE : (chartAt Domain p).symm y∈(frames j).baseSet) :
    localTensor d ρ j p ((chartAt Domain p).symm y)=localTensor d ρ j q ((chartAt Domain p).symm y) := by
  have hxy : (chartAt Domain q).symm (transition p q y)=(chartAt Domain p).symm y :=
    (chartAt Domain q).left_inv hy.2
  have hqt : transition p q y∈(chartAt Domain q).target := (chartAt Domain q).map_source hy.2
  have hEq : (chartAt Domain q).symm (transition p q y)∈(frames j).baseSet := by rwa [hxy]
  have hself (v : MatrixFiber rank) : (frames j).coordChangeL ℝ (frames j) ((chartAt Domain p).symm y) v=v := by
    have h := BundleFrameLpTransport.frame_coordinate (frames j) (frames j) ⟨hE,hE⟩
      ((frames j).symmL ℝ ((chartAt Domain p).symm y) v)
    simpa only [(frames j).continuousLinearMapAt_symmL hE] using h
  have hJ (a i : Fin 4) : CoordinatePullback.jacobian (transition p q) y a i=
      (fderiv ℝ (transition p q) y (EuclideanSpace.single a 1)) i := by
    rw [LocalCoordinatePullback.jacobian_eq_at (transition p q) y
      (((transition_smooth p q).contDiffAt ((transition p q).open_source.mem_nhds hy)).differentiableAt (by simp)),
      EuclideanSpace.basisFun_apply]
  apply BundleTwoTensorCoordinates.coefficients_injective (frames j) p _ _ hy.1 hE
  intro a b
  have hc := BundleTwoTensorTransition.coefficients_chart (frames j) (frames j) p q
    (localTensor d ρ j q) hy ⟨hE,hE⟩ a b
  rw [hself] at hc
  simp_rw [coefficients_local d ρ j q hqt hEq] at hc
  have hF := PrincipalReferenceChartCurvature.chart_covariance d ρ hρ j p q hy hE a b
  simp_rw [hJ] at hF
  exact (coefficients_local d ρ j p hy.1 hE a b).trans (hF.trans hc.symm)

end
end YangMillsUniqueness.Geometry.PrincipalReferenceCurvatureTensor
