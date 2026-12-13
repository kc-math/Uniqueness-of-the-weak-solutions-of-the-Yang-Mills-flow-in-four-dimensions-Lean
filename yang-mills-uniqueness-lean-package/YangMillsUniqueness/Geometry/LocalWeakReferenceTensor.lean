import YangMillsUniqueness.Geometry.WeakReferenceCovariantFrames
import YangMillsUniqueness.Geometry.BundleTwoTensorCoordinates
import YangMillsUniqueness.Geometry.RiemannianPatchAE

/-!
# Actual local bundle two-tensor of the completed weak reference derivative

The tensor acts on two genuine tangent vectors and takes values in the
actual bundle fiber. Its coefficients are the constructed D-Gamma+B^0
class. Smooth target-frame changes reconstruct the same tensor AE.
This does not yet establish agreement across different spatial charts.
-/

namespace YangMillsUniqueness.Geometry.LocalWeakReferenceTensor
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (e : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas e]
  {p : M} (s : Patch p) (hK : MapsTo (chartAt Domain p).symm s.K e.baseSet)

def representative (z : OneFormH1Space.Space (rank := rank) s.U) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x :=
  BundleTwoTensorCoordinates.lift e p (fun y a i => CompactReferenceWeakH1.covariant e p s hK z y a i) x

theorem coefficients_representative (z : OneFormH1Space.Space (rank := rank) s.U)
    {y : Domain} (hy : y ∈ s.U) (a i : Fin 4) :
    BundleTwoTensorCoordinates.coefficients e p (representative e s hK z) y a i =
      CompactReferenceWeakH1.covariant e p s hK z y a i := by
  change BundleTwoTensorCoordinates.coefficients e p
    (BundleTwoTensorCoordinates.lift e p (fun y a i => CompactReferenceWeakH1.covariant e p s hK z y a i)) y a i = _
  exact BundleTwoTensorCoordinates.coefficients_lift e p
    (fun y a i => CompactReferenceWeakH1.covariant e p s hK z y a i)
    (s.patch_target hy) (hK (s.patch_compact hy)) a i

theorem coefficient_metric_energy (z : OneFormH1Space.Space (rank := rank) s.U)
    {y : Domain} (hy : y ∈ s.U)
    (u : OrthonormalBasis (Fin 4) ℝ (TangentSpace I ((chartAt Domain p).symm y))) :
    ManifoldIntrinsicEnergy.tensorNormSq p y (fun a i => CompactReferenceWeakH1.covariant e p s hK z y a i) =
      ∑ a : Fin 4, ∑ i : Fin 4,
        ‖e.continuousLinearMapAt ℝ ((chartAt Domain p).symm y)
          (representative e s hK z ((chartAt Domain p).symm y) (u a) (u i))‖ ^ 2 := by
  rw [ManifoldIntrinsicEnergy.tensor_intrinsic p (s.patch_target hy) u]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  rw [representative, BundleTwoTensorCoordinates.target_coordinates e p _ (hK (s.patch_compact hy)),
    (chartAt Domain p).right_inv (s.patch_target hy)]

variable (f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas f]
  (hEF : MapsTo (chartAt Domain p).symm s.K (e.baseSet ∩ f.baseSet))

theorem frame_representative_ae (z : OneFormH1Space.Space (rank := rank) s.U) :
    ∀ᵐ y ∂domainMeasure s.U,
      representative f s (fun _ hy => (hEF hy).2) (SmoothBundleFrame.equivalence e f p s hEF z) ((chartAt Domain p).symm y) =
        representative e s (fun _ hy => (hEF hy).1) z ((chartAt Domain p).symm y) := by
  filter_upwards [WeakReferenceCovariantFrames.covariant_ae e f p s hEF z,
    ae_restrict_mem s.open_patch.measurableSet] with y hc hy
  apply BundleTwoTensorCoordinates.coefficients_injective f p _ _ (s.patch_target hy) (hEF (s.patch_compact hy)).2
  intro a i
  rw [coefficients_representative f s _ _ hy a i]
  have he := BundleTwoTensorCoordinates.frame_coordinates f e p
    (representative e s (fun _ hz => (hEF hz).1) z) (hEF (s.patch_compact hy)).symm a i
  rw [coefficients_representative e s _ z hy a i] at he
  exact (hc a i).trans he

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M]

theorem frame_representative_volume_ae (z : OneFormH1Space.Space (rank := rank) s.U) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict s.region,
      representative f s (fun _ hy => (hEF hy).2) (SmoothBundleFrame.equivalence e f p s hEF z) x =
        representative e s (fun _ hy => (hEF hy).1) z x :=
  (RiemannianPatchAE.ae_iff s).mpr (frame_representative_ae e s f hEF z)

end
end YangMillsUniqueness.Geometry.LocalWeakReferenceTensor
