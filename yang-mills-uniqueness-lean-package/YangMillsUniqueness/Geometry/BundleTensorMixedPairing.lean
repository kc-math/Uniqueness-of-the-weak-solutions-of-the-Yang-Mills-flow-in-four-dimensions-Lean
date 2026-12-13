import YangMillsUniqueness.Geometry.BundleCotangentMetric

/-! The mixed two-tensor Hilbert pairing in an actual tangent frame is
the double inverse-metric contraction. Both tensors are independent; this
is the bilinear identity needed for the weak curvature/test equation. -/

namespace YangMillsUniqueness.Geometry.BundleTensorMixedPairing
noncomputable section
open Bundle Set Spatial.WeakCoulombAlignment
open scoped BigOperators
set_option maxHeartbeats 1400000
variable {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [TopologicalSpace (TotalSpace Domain E)] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, InnerProductSpace ℝ (E b)] [∀ b, CompleteSpace (E b)] [FiberBundle Domain E]
  (e : Trivialization Domain (π Domain E)) [e.IsLinear ℝ]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem tensor_pairing_eq_inverse {b : B} (hb : b∈e.baseSet)
    (u : OrthonormalBasis (Fin 4) ℝ (E b)) (F H : Fin 4 → Fin 4 → V) :
    ∑ a : Fin 4, ∑ d : Fin 4,
      inner ℝ (BundleCotangentMetric.tensor e b F (u a) (u d))
        (BundleCotangentMetric.tensor e b H (u a) (u d))=
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        ((BundleCoordinateGram.gram e b)⁻¹ i j*(BundleCoordinateGram.gram e b)⁻¹ k l)*
          inner ℝ (F i k) (H j l) := by
  simp_rw [BundleCotangentMetric.tensor_apply]
  rw [Finset.sum_comm]
  simp_rw [BundleCotangentMetric.hilbertPairing_eq_inverse e hb u]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum,BundleCotangentMetric.hilbertPairing_eq_inverse e hb u]
  simp only [Finset.mul_sum,mul_assoc]

end
end YangMillsUniqueness.Geometry.BundleTensorMixedPairing
