import YangMillsUniqueness.Geometry.BundleFlatReferenceCoordinates
import YangMillsUniqueness.Geometry.ChartVectorDerivative
import YangMillsUniqueness.Geometry.LocalFrameReferenceH1

/-! The actual smooth local flat connection, evaluated on the genuine
coordinate tangent frame, has exactly the previously constructed
Euclidean coefficient -dT*T inverse. -/

namespace YangMillsUniqueness.Geometry.BundleFlatReferenceChart
noncomputable section
open Bundle Manifold Set Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open ManifoldVectorDerivative
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (e f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [MemTrivializationAtlas e] [MemTrivializationAtlas f] (p : M)

theorem flat_coordinate {s : ∀ x, E x} (hs : BundleFlatDerivative.Smooth (rank := rank) s)
    {y : Domain} (hy : y ∈ SmoothBundleFrame.source e f p) (i : Fin 4) :
    f.continuousLinearMapAt ℝ ((chartAt Domain p).symm y)
      (BundleFlatDerivative.flat e s ((chartAt Domain p).symm y)
        (frame p ((chartAt Domain p).symm y) i)) =
      fderiv ℝ (fun z => BundleFlatDerivative.coordinates f s ((chartAt Domain p).symm z)) y
        (EuclideanSpace.single i 1) +
      LocalFrameReferenceH1.coefficients e f p y i
        (BundleFlatDerivative.coordinates f s ((chartAt Domain p).symm y)) := by
  let x := (chartAt Domain p).symm y
  have hyt := SmoothBundleFrame.source_target e f p hy
  have hx : x ∈ (chartAt Domain p).source := (chartAt Domain p).map_target hyt
  have hxf := SmoothBundleFrame.source_frames e f p hy
  have hxy : chartAt Domain p x = y := (chartAt Domain p).right_inv hyt
  have hq := (BundleFlatDerivative.coordinates_smoothAt f hs hxf.2).mdifferentiableAt (by simp)
  have hT : MDifferentiableAt I 𝓘(ℝ, MatrixFiber rank →L[ℝ] MatrixFiber rank)
      (BundleFlatReferenceCoordinates.transition e f) x :=
    ((contMDiffOn_coordChangeL (n := (⊤ : ℕ∞)) e f).contMDiffAt
      ((e.open_baseSet.inter f.open_baseSet).mem_nhds hxf)).mdifferentiableAt (by simp)
  have hdq := ChartVectorDerivative.coordinate p hx hq i
  have hdT := ChartVectorDerivative.coordinate p hx hT i
  rw [hxy] at hdq hdT
  have hb : BundleFlatReferenceCoordinates.coefficient e f x (frame p x i) =
      LocalFrameReferenceH1.coefficients e f p y i := by
    unfold BundleFlatReferenceCoordinates.coefficient LocalFrameReferenceH1.coefficients
    rw [hdT]
    rfl
  have h := BundleFlatReferenceCoordinates.flat_coordinate e f hs hxf (frame p x i)
  rw [hdq, hb] at h
  exact h

end
end YangMillsUniqueness.Geometry.BundleFlatReferenceChart
