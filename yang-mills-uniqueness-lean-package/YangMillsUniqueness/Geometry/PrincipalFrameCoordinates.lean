import YangMillsUniqueness.Geometry.PrincipalFrameCocycle
import YangMillsUniqueness.Geometry.MatrixRightLogarithm
import YangMillsUniqueness.Geometry.LocalFrameReferenceH1

/-! Actual group-coordinate logarithmic derivatives identify the flat
reference coefficient with an inner Lie derivation. -/

namespace YangMillsUniqueness.Geometry.PrincipalFrameCoordinates
noncomputable section
open Bundle Manifold Set Filter Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  {ι : Type*} {G : ClosedMatrixGroup rank}
  {frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)}
  [∀ i, MemTrivializationAtlas (frames i)]
  (d : PrincipalFrameCocycle.Data G frames) (k j : ι) (p : M)

def coordinate (y : Domain) : MatrixFiber rank := d.transition k j ((chartAt Domain p).symm y)

omit [RiemannianBundle (fun x : M => TangentSpace I x)]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem smooth : ContDiffOn ℝ (⊤ : ℕ∞) (coordinate d k j p) (SmoothBundleFrame.source (frames k) (frames j) p) := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact (d.smooth k j).comp ((contMDiffOn_chart_symm (x := p)).mono
    (SmoothBundleFrame.source_target (frames k) (frames j) p)) (SmoothBundleFrame.source_frames (frames k) (frames j) p)

omit [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I (⊤ : ℕ∞) M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem group_eventually {y : Domain} (hy : y ∈ SmoothBundleFrame.source (frames k) (frames j) p) :
    ∀ᶠ z in 𝓝 y, coordinate d k j p z ∈ G.carrier :=
  Filter.Eventually.mono ((SmoothBundleFrame.source_open (frames k) (frames j) p).mem_nhds hy)
    fun _ hz => d.group_mem k j _ (SmoothBundleFrame.source_frames (frames k) (frames j) p hz)

def potential (y : Domain) (i : Fin 4) : MatrixFiber rank :=
  -(fderiv ℝ (coordinate d k j p) y (EuclideanSpace.single i 1)*MatrixFiber.transpose (coordinate d k j p y))

omit [RiemannianBundle (fun x : M => TangentSpace I x)]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem potential_smooth (i : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => potential d k j p y i)
    (SmoothBundleFrame.source (frames k) (frames j) p) := by
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (coordinate d k j p))
      (SmoothBundleFrame.source (frames k) (frames j) p) := by
    intro y hy
    exact (((smooth d k j p).contDiffAt ((SmoothBundleFrame.source_open (frames k) (frames j) p).mem_nhds hy)).fderiv_right
      (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
  exact ((hd.clm_apply contDiffOn_const).mul (MatrixFiber.transposeL.contDiff.comp_contDiffOn (smooth d k j p))).neg

omit [RiemannianBundle (fun x : M => TangentSpace I x)]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem potential_mem_lie {y : Domain} (hy : y ∈ SmoothBundleFrame.source (frames k) (frames j) p) (i : Fin 4) :
    potential d k j p y i ∈ G.lie :=
  G.lie.neg_mem (MatrixRightLogarithm.mem_lie G
    (((smooth d k j p).contDiffAt ((SmoothBundleFrame.source_open (frames k) (frames j) p).mem_nhds hy)).differentiableAt (by simp))
    (group_eventually d k j p hy) (EuclideanSpace.single i 1))

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem coefficient_action {y : Domain} (hy : y ∈ SmoothBundleFrame.source (frames k) (frames j) p)
    (i : Fin 4) (u : MatrixFiber rank) :
    LocalFrameReferenceH1.coefficients (frames k) (frames j) p y i u = ⁅potential d k j p y i,u⁆ := by
  have hF := ((SmoothBundleFrame.field_smooth (frames k) (frames j) p).contDiffAt
    ((SmoothBundleFrame.source_open (frames k) (frames j) p).mem_nhds hy)).differentiableAt (by simp)
  have hg := ((smooth d k j p).contDiffAt
    ((SmoothBundleFrame.source_open (frames k) (frames j) p).mem_nhds hy)).differentiableAt (by simp)
  let w := SmoothBundleFrame.inverseField (frames k) (frames j) p y u
  have he : (fun z => SmoothBundleFrame.field (frames k) (frames j) p z w) =ᶠ[𝓝 y]
      fun z => ClosedMatrixGroup.conjugate (coordinate d k j p z) w := by
    filter_upwards [(SmoothBundleFrame.source_open (frames k) (frames j) p).mem_nhds hy] with z hz
    exact d.action k j _ (SmoothBundleFrame.source_frames (frames k) (frames j) p hz) w
  have hd := congrArg (fun L : Domain →L[ℝ] MatrixFiber rank => L (EuclideanSpace.single i 1)) (he.fderiv_eq (𝕜 := ℝ))
  rw [OperatorFieldDerivative.apply_const hF w, MatrixRightLogarithm.adjoint_derivative G hg
    (group_eventually d k j p hy)] at hd
  have hu : ClosedMatrixGroup.conjugate (coordinate d k j p y) w = u := by
    change ClosedMatrixGroup.conjugate (d.transition k j ((chartAt Domain p).symm y)) w = u
    rw [← d.action k j _ (SmoothBundleFrame.source_frames (frames k) (frames j) p hy) w]
    exact ContinuousLinearEquiv.apply_symm_apply _ u
  rw [hu] at hd
  change -(fderiv ℝ (SmoothBundleFrame.field (frames k) (frames j) p) y (EuclideanSpace.single i 1) w) = _
  rw [hd]
  simp only [potential, Ring.lie_def, neg_mul, mul_neg]
  noncomm_ring

end
end YangMillsUniqueness.Geometry.PrincipalFrameCoordinates
