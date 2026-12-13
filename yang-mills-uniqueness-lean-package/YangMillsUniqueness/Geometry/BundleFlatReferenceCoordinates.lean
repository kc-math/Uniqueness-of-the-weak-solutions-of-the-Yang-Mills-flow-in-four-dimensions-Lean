import YangMillsUniqueness.Geometry.ManifoldOperatorDerivative
import YangMillsUniqueness.Geometry.BundleFlatDerivative
import YangMillsUniqueness.Geometry.BundleFrameLpTransport

/-!
# Actual coefficients of a local flat reference in another smooth frame

The coordinate formula is obtained by differentiating the actual bundle
coordinate-change identity. It is an identity for the constructed flat
derivative, not an assumed affine connection transformation law.
-/

namespace YangMillsUniqueness.Geometry.BundleFlatReferenceCoordinates
noncomputable section
open Bundle Manifold Set Filter Spatial.WeakCoulombAlignment ManifoldTangentMetric
open ManifoldVectorDerivative
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (e f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [MemTrivializationAtlas e] [MemTrivializationAtlas f]

def transition (x : M) : MatrixFiber rank →L[ℝ] MatrixFiber rank := e.coordChangeL ℝ f x
def coefficient (x : M) (v : TangentSpace I x) : MatrixFiber rank →L[ℝ] MatrixFiber rank :=
  -(derivative (transition e f) x v).comp ((e.coordChangeL ℝ f x).symm : MatrixFiber rank →L[ℝ] MatrixFiber rank)

omit [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem coordinates_change {s : ∀ x, E x} {x : M} (hx : x ∈ e.baseSet ∩ f.baseSet) :
    BundleFlatDerivative.coordinates f s =ᶠ[𝓝 x]
      fun y => transition e f y (BundleFlatDerivative.coordinates e s y) := by
  filter_upwards [(e.open_baseSet.inter f.open_baseSet).mem_nhds hx] with y hy
  exact (BundleFrameLpTransport.frame_coordinate e f hy (s y)).symm

omit [IsManifold I (⊤ : ℕ∞) M] in
theorem flat_coordinate {s : ∀ x, E x} (hs : BundleFlatDerivative.Smooth (rank := rank) s)
    {x : M} (hx : x ∈ e.baseSet ∩ f.baseSet) (v : TangentSpace I x) :
    f.continuousLinearMapAt ℝ x (BundleFlatDerivative.flat e s x v) =
      derivative (BundleFlatDerivative.coordinates f s) x v +
        coefficient e f x v (BundleFlatDerivative.coordinates f s x) := by
  have hT : MDifferentiableAt I 𝓘(ℝ, MatrixFiber rank →L[ℝ] MatrixFiber rank) (transition e f) x :=
    ((contMDiffOn_coordChangeL (n := (⊤ : ℕ∞)) e f).contMDiffAt
      ((e.open_baseSet.inter f.open_baseSet).mem_nhds hx)).mdifferentiableAt (by simp)
  have hq := (BundleFlatDerivative.coordinates_smoothAt e hs hx.1).mdifferentiableAt (by simp)
  have hd : derivative (BundleFlatDerivative.coordinates f s) x v =
      derivative (transition e f) x v (BundleFlatDerivative.coordinates e s x) +
        transition e f x (derivative (BundleFlatDerivative.coordinates e s) x v) := by
    rw [show derivative (BundleFlatDerivative.coordinates f s) x =
      derivative (fun y => transition e f y (BundleFlatDerivative.coordinates e s y)) x from
      (coordinates_change e f hx).mfderiv_eq]
    exact ManifoldOperatorDerivative.apply hT hq v
  have hv := BundleFrameLpTransport.frame_coordinate e f hx
    (BundleFlatDerivative.flat e s x v)
  have hcoords := BundleFrameLpTransport.frame_coordinate e f hx (s x)
  change transition e f x (BundleFlatDerivative.coordinates e s x) =
    BundleFlatDerivative.coordinates f s x at hcoords
  change transition e f x (e.continuousLinearMapAt ℝ x (BundleFlatDerivative.flat e s x v)) = _ at hv
  rw [BundleFlatDerivative.flat, ContinuousLinearMap.comp_apply, e.continuousLinearMapAt_symmL hx.1] at hv
  change f.continuousLinearMapAt ℝ x ((e.symmL ℝ x)
    (derivative (BundleFlatDerivative.coordinates e s) x v)) = _
  rw [← hv, hd, coefficient, neg_apply, ContinuousLinearMap.comp_apply, ← hcoords]
  change transition e f x (derivative (BundleFlatDerivative.coordinates e s) x v) =
    (derivative (transition e f) x v (BundleFlatDerivative.coordinates e s x) +
      transition e f x (derivative (BundleFlatDerivative.coordinates e s) x v)) +
      -(derivative (transition e f) x v (((e.coordChangeL ℝ f x).symm)
        ((e.coordChangeL ℝ f x) (BundleFlatDerivative.coordinates e s x))))
  rw [ContinuousLinearEquiv.symm_apply_apply]
  abel

end
end YangMillsUniqueness.Geometry.BundleFlatReferenceCoordinates
