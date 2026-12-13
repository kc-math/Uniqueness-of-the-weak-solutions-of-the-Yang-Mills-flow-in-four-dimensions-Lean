import YangMillsUniqueness.Geometry.PrincipalFrameCoordinates

/-! Differentiating the actual group cocycle gives the inhomogeneous
principal connection law, including any central Lie-algebra component. -/

namespace YangMillsUniqueness.Geometry.PrincipalCocycleDifferential
noncomputable section
open Bundle Manifold Set Filter Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
variable {rank : ℕ}

theorem rightlog_product (Q R D E : MatrixFiber rank) (hR : R*MatrixFiber.transpose R = 1) :
    (D*R+Q*E)*MatrixFiber.transpose (Q*R) =
      D*MatrixFiber.transpose Q + ClosedMatrixGroup.conjugate Q (E*MatrixFiber.transpose R) := by
  rw [MatrixFiber.transpose_mul, add_mul]
  calc
    _ = D*(R*MatrixFiber.transpose R)*MatrixFiber.transpose Q +
        Q*(E*MatrixFiber.transpose R)*MatrixFiber.transpose Q := by noncomm_ring
    _ = _ := by rw [hR,mul_one]; rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  {ι : Type*} {G : ClosedMatrixGroup rank}
  {frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)}
  [∀ i, MemTrivializationAtlas (frames i)]
  (d : PrincipalFrameCocycle.Data G frames) (k j m : ι) (p : M)

theorem potential_chain {y : Domain}
    (hkj : y ∈ SmoothBundleFrame.source (frames k) (frames j) p)
    (hjm : y ∈ SmoothBundleFrame.source (frames j) (frames m) p) (i : Fin 4) :
    PrincipalFrameCoordinates.potential d k m p y i = PrincipalFrameCoordinates.potential d j m p y i +
      ClosedMatrixGroup.conjugate (PrincipalFrameCoordinates.coordinate d j m p y)
        (PrincipalFrameCoordinates.potential d k j p y i) := by
  have hjmd := ((PrincipalFrameCoordinates.smooth d j m p).contDiffAt
    ((SmoothBundleFrame.source_open (frames j) (frames m) p).mem_nhds hjm)).differentiableAt (by simp)
  have hkjd := ((PrincipalFrameCoordinates.smooth d k j p).contDiffAt
    ((SmoothBundleFrame.source_open (frames k) (frames j) p).mem_nhds hkj)).differentiableAt (by simp)
  have he : PrincipalFrameCoordinates.coordinate d k m p =ᶠ[𝓝 y]
      fun z => PrincipalFrameCoordinates.coordinate d j m p z * PrincipalFrameCoordinates.coordinate d k j p z := by
    filter_upwards [(SmoothBundleFrame.source_open (frames k) (frames j) p).mem_nhds hkj,
      (SmoothBundleFrame.source_open (frames j) (frames m) p).mem_nhds hjm] with z hzkj hzjm
    have hx := SmoothBundleFrame.source_frames (frames k) (frames j) p hzkj
    have hm := SmoothBundleFrame.source_frames (frames j) (frames m) p hzjm
    exact d.cocycle k j m _ hx.1 hx.2 hm.2
  have hd := congrArg (fun L : Domain →L[ℝ] MatrixFiber rank => L (EuclideanSpace.single i 1)) (he.fderiv_eq (𝕜 := ℝ))
  rw [MatrixRightLogarithm.derivative_mul hjmd hkjd] at hd
  have hx := SmoothBundleFrame.source_frames (frames k) (frames j) p hkj
  have hm := SmoothBundleFrame.source_frames (frames j) (frames m) p hjm
  have hv : PrincipalFrameCoordinates.coordinate d k m p y =
      PrincipalFrameCoordinates.coordinate d j m p y * PrincipalFrameCoordinates.coordinate d k j p y :=
    d.cocycle k j m _ hx.1 hx.2 hm.2
  have hR : PrincipalFrameCoordinates.coordinate d k j p y *
      MatrixFiber.transpose (PrincipalFrameCoordinates.coordinate d k j p y) = 1 := G.orthogonal _ (d.group_mem k j _ hx)
  simp only [PrincipalFrameCoordinates.potential]
  rw [hd,hv,rightlog_product _ _ _ _ hR]
  simp only [neg_add,ClosedMatrixGroup.conjugate,mul_neg,neg_mul]

end
end YangMillsUniqueness.Geometry.PrincipalCocycleDifferential
