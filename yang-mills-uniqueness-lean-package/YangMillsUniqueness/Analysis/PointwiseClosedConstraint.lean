import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Real.Lemmas
import YangMillsUniqueness.Geometry.ClosedMatrixGroup

/-!
# One spatial null set for all parameters of a continuous raw path

Only countably many almost-everywhere constraints are intersected, along
an actual dense sequence in the parameter space. Continuity and closedness
then recover every parameter. No joint measurability or uncountable
intersection of null sets is assumed.
-/

namespace YangMillsUniqueness.PointwiseClosedConstraint

noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology

variable {P X V : Type*} [TopologicalSpace P] [SeparableSpace P] [Nonempty P]
  [MeasurableSpace X] [TopologicalSpace V] {μ : Measure X}

/-- Per-parameter almost-everywhere membership in a closed set becomes
membership for every parameter outside one null set, for a.e. continuous raw paths. -/
theorem ae_all_mem_of_continuous {K : Set V} (hK : IsClosed K) {f : P → X → V}
    (hmem : ∀ t, ∀ᵐ x ∂μ, f t x ∈ K)
    (hcontinuous : ∀ᵐ x ∂μ, Continuous (fun t => f t x)) :
    ∀ᵐ x ∂μ, ∀ t, f t x ∈ K := by
  have hdense : ∀ᵐ x ∂μ, ∀ n : ℕ, f (TopologicalSpace.denseSeq P n) x ∈ K :=
    ae_all_iff.mpr (fun n => hmem (TopologicalSpace.denseSeq P n))
  filter_upwards [hdense, hcontinuous] with x hx hcx
  have hclosed : IsClosed ((fun t => f t x) ⁻¹' K) := hK.preimage hcx
  have hsubset : Set.range (TopologicalSpace.denseSeq P) ⊆ (fun t => f t x) ⁻¹' K := by
    rintro _ ⟨n, rfl⟩
    exact hx n
  have hclosure := closure_minimal hsubset hclosed
  intro t
  apply hclosure
  rw [(TopologicalSpace.denseRange_denseSeq P).closure_range]
  exact mem_univ t

section MatrixGroup
open Geometry
variable {rank : ℕ}

/-- Proper closed-group membership holds at every time on a common full-measure spatial set. -/
theorem ae_all_mem_group (G : ClosedMatrixGroup rank) {f : P → X → MatrixFiber rank}
    (hmem : ∀ t, ∀ᵐ x ∂μ, f t x ∈ G.carrier)
    (hcontinuous : ∀ᵐ x ∂μ, Continuous (fun t => f t x)) :
    ∀ᵐ x ∂μ, ∀ t, f t x ∈ G.carrier :=
  ae_all_mem_of_continuous G.closed hmem hcontinuous

/-- Both actual orthogonality equations hold for all parameters outside one null set. -/
theorem ae_all_group_constraints (G : ClosedMatrixGroup rank) {f : P → X → MatrixFiber rank}
    (hmem : ∀ t, ∀ᵐ x ∂μ, f t x ∈ G.carrier)
    (hcontinuous : ∀ᵐ x ∂μ, Continuous (fun t => f t x)) :
    ∀ᵐ x ∂μ, ∀ t, f t x ∈ G.carrier ∧
      f t x * MatrixFiber.transpose (f t x) = 1 ∧
      MatrixFiber.transpose (f t x) * f t x = 1 := by
  filter_upwards [ae_all_mem_group G hmem hcontinuous] with x hx
  exact fun t => ⟨hx t, G.orthogonal _ (hx t), G.left_inverse (hx t)⟩

end MatrixGroup

end

noncomputable section
open MeasureTheory Set Geometry
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {rank : ℕ} {T : ℝ}

/-- The closed-group conclusion on the actual closed time interval, including its endpoints. -/
theorem interval_ae_all_group_constraints (hT : 0 ≤ T) (G : ClosedMatrixGroup rank)
    {f : Icc (0 : ℝ) T → X → MatrixFiber rank}
    (hmem : ∀ t, ∀ᵐ x ∂μ, f t x ∈ G.carrier)
    (hcontinuous : ∀ᵐ x ∂μ, Continuous (fun t => f t x)) :
    ∀ᵐ x ∂μ, ∀ t, f t x ∈ G.carrier ∧
      f t x * MatrixFiber.transpose (f t x) = 1 ∧
      MatrixFiber.transpose (f t x) * f t x = 1 := by
  letI : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  exact ae_all_group_constraints G hmem hcontinuous

end
end YangMillsUniqueness.PointwiseClosedConstraint
