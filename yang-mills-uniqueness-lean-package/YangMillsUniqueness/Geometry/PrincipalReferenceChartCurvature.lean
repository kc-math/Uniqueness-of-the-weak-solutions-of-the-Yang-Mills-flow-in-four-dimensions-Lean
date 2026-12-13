import YangMillsUniqueness.Geometry.PrincipalReferenceCurvature
import YangMillsUniqueness.Geometry.BundleOneFormTransition
import YangMillsUniqueness.Geometry.LocalCoordinatePullback

/-! Coordinate covariance of the actual smooth principal reference
curvature. Its potentials are coefficients of the same tangent one-form,
so the genuine chart Jacobian law and local curvature chain rule apply. -/

namespace YangMillsUniqueness.Geometry.PrincipalReferenceChartCurvature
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

include hρ in
theorem field_chart (j : ι) (p q : M) {y : Domain} (hy : y∈(transition p q).source)
    (hE : (chartAt Domain p).symm y∈(frames j).baseSet) (a : Fin 4) :
    field d ρ j p y a=CoordinatePullback.connection (transition p q) (field d ρ j q) y a := by
  let x := (chartAt Domain p).symm y
  have hp := (chartAt Domain p).map_target hy.1
  have hq : x∈(chartAt Domain q).source := hy.2
  have hjp : y∈SmoothBundleFrame.source (frames j) (frames j) p :=
    ⟨x,⟨hp,hE,hE⟩,(chartAt Domain p).right_inv hy.1⟩
  have hjq : transition p q y∈SmoothBundleFrame.source (frames j) (frames j) q :=
    ⟨x,⟨hq,hE,hE⟩,rfl⟩
  have hleft := PrincipalReferenceOneForm.coordinates d ρ hρ j p hjp a
  have hxy : (chartAt Domain q).symm (transition p q y)=x := (chartAt Domain q).left_inv hq
  have hright (b : Fin 4) : PrincipalReferenceOneForm.form d ρ j x (frame q x b)=
      field d ρ j q (transition p q y) b := by
    have h := PrincipalReferenceOneForm.coordinates d ρ hρ j q hjq b
    rw [hxy] at h
    exact h
  change PrincipalReferenceOneForm.form d ρ j x (frame p x a)=field d ρ j p y a at hleft
  rw [← hleft,BundleOneFormTransition.tangent_frame_expansion p q hp hq a,map_sum]
  simp only [map_smul,CoordinatePullback.connection]
  apply Finset.sum_congr rfl
  intro b _
  rw [hright b,(chartAt Domain p).right_inv hy.1]
  rw [LocalCoordinatePullback.jacobian_eq_at (transition p q) y
    (((transition_smooth p q).contDiffAt ((transition p q).open_source.mem_nhds hy)).differentiableAt (by simp))]
  rw [EuclideanSpace.basisFun_apply]

include hρ in
theorem chart_covariance (j : ι) (p q : M) {y : Domain} (hy : y∈(transition p q).source)
    (hE : (chartAt Domain p).symm y∈(frames j).baseSet) (a b : Fin 4) :
    curvature d ρ j p y a b=
      ∑ i : Fin 4, ∑ k : Fin 4,
        (CoordinatePullback.jacobian (transition p q) y a i*
          CoordinatePullback.jacobian (transition p q) y b k) • curvature d ρ j q (transition p q y) i k := by
  let W := (transition p q).source∩SmoothBundleFrame.source (frames j) (frames j) p
  have hW : IsOpen W := (transition p q).open_source.inter (SmoothBundleFrame.source_open (frames j) (frames j) p)
  have hx : y∈W := ⟨hy,⟨(chartAt Domain p).symm y,
    ⟨(chartAt Domain p).map_target hy.1,hE,hE⟩,(chartAt Domain p).right_inv hy.1⟩⟩
  have hfield (i : Fin 4) : (fun z => field d ρ j p z i) =ᶠ[𝓝 y]
      fun z => CoordinatePullback.connection (transition p q) (field d ρ j q) z i := by
    filter_upwards [hW.mem_nhds hx] with z hz
    exact field_chart d ρ hρ j p q hz.1
      (SmoothBundleFrame.source_frames (frames j) (frames j) p hz.2).1 i
  have hjq : transition p q y∈SmoothBundleFrame.source (frames j) (frames j) q :=
    ⟨(chartAt Domain p).symm y,⟨hy.2,hE,hE⟩,rfl⟩
  exact (LocalCoordinateGauge.curvature_congr_germ hfield a b).trans
    (LocalCoordinatePullback.curvature_connection_at (transition p q) (field d ρ j q) y
      ((transition_smooth p q).contDiffAt ((transition p q).open_source.mem_nhds hy))
      (fun i => (field_smooth d ρ hρ j q i).contDiffAt
        ((SmoothBundleFrame.source_open (frames j) (frames j) q).mem_nhds hjq)) a b)

end
end YangMillsUniqueness.Geometry.PrincipalReferenceChartCurvature
