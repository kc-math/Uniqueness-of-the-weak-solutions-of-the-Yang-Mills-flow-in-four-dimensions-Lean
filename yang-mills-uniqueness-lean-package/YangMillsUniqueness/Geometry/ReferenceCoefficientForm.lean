import YangMillsUniqueness.Geometry.PartitionReferenceCoefficients

/-!
# The reference coefficient is an actual endomorphism-valued one-form

The target frame is fixed. Its reference coefficient is built from
actual manifold derivatives of the source-frame transitions. Linearity
in the tangent argument is constructed, rather than postulated. Its
coordinate components are the previously constructed partition fields.
-/

namespace YangMillsUniqueness.Geometry.ReferenceCoefficientForm
noncomputable section
open Bundle Manifold Set Filter Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open ManifoldVectorDerivative
open scoped Bundle ContDiff Topology BigOperators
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

def flatForm (x : M) : TangentSpace I x →L[ℝ] (MatrixFiber rank →L[ℝ] MatrixFiber rank) :=
  -(((ContinuousLinearMap.compL ℝ (MatrixFiber rank) (MatrixFiber rank) (MatrixFiber rank)).flip
    ((e.coordChangeL ℝ f x).symm : MatrixFiber rank →L[ℝ] MatrixFiber rank)).comp
      (derivative (BundleFlatReferenceCoordinates.transition e f) x))

omit [IsManifold I (⊤ : ℕ∞) M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem flatForm_apply (x : M) (v : TangentSpace I x) :
    flatForm e f x v = BundleFlatReferenceCoordinates.coefficient e f x v := by
  ext u
  rfl

variable [RiemannianBundle (fun x : M => TangentSpace I x)] (p : M)

theorem flat_coordinates {y : Domain} (hy : y ∈ SmoothBundleFrame.source e f p) (i : Fin 4) :
    flatForm e f ((chartAt Domain p).symm y) (frame p ((chartAt Domain p).symm y) i) =
      LocalFrameReferenceH1.coefficients e f p y i := by
  let x := (chartAt Domain p).symm y
  have hyt := SmoothBundleFrame.source_target e f p hy
  have hxf := SmoothBundleFrame.source_frames e f p hy
  have hT : MDifferentiableAt I 𝓘(ℝ, MatrixFiber rank →L[ℝ] MatrixFiber rank)
      (BundleFlatReferenceCoordinates.transition e f) x :=
    ((contMDiffOn_coordChangeL (n := (⊤ : ℕ∞)) e f).contMDiffAt
      ((e.open_baseSet.inter f.open_baseSet).mem_nhds hxf)).mdifferentiableAt (by simp)
  have hd := ChartVectorDerivative.coordinate p ((chartAt Domain p).map_target hyt) hT i
  rw [(chartAt Domain p).right_inv hyt] at hd
  rw [flatForm_apply]
  unfold BundleFlatReferenceCoordinates.coefficient LocalFrameReferenceH1.coefficients
  rw [hd]
  rfl

variable {ι : Type*} [Fintype ι]
  (frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [∀ k, MemTrivializationAtlas (frames k)]
  (ρ : SmoothPartitionOfUnity ι I M univ)
  (hρ : ρ.IsSubordinate (fun k => (frames k).baseSet))

def form (x : M) : TangentSpace I x →L[ℝ] (MatrixFiber rank →L[ℝ] MatrixFiber rank) :=
  ∑ k : ι, ρ k x • flatForm (frames k) f x

include hρ in
theorem coordinates {y : Domain} (hy : y ∈ SmoothBundleFrame.source f f p) (i : Fin 4) :
    form f frames ρ ((chartAt Domain p).symm y) (frame p ((chartAt Domain p).symm y) i) =
      PartitionReferenceCoefficients.coefficients frames ρ f p y i := by
  simp only [form, sum_apply, smul_apply,
    PartitionReferenceCoefficients.coefficients, PartitionReferenceCoefficients.weight]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : ρ k ((chartAt Domain p).symm y) = 0
  · simp only [hk, zero_smul]
  · have hxe := hρ k (subset_tsupport (ρ k) hk)
    have hys : y ∈ SmoothBundleFrame.source (frames k) f p :=
      ⟨(chartAt Domain p).symm y,
        ⟨(chartAt Domain p).map_target (SmoothBundleFrame.source_target f f p hy), hxe,
          (SmoothBundleFrame.source_frames f f p hy).1⟩,
        (chartAt Domain p).right_inv (SmoothBundleFrame.source_target f f p hy)⟩
    rw [flat_coordinates (frames k) f p hys i]

end
end YangMillsUniqueness.Geometry.ReferenceCoefficientForm
