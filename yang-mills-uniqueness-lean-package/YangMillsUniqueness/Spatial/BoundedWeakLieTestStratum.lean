import YangMillsUniqueness.Spatial.BoundedCompactOneFormApproximation
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Compact bounded weak Lie tests at a fixed natural component bound.
The topology uses only their actual L2 values and weak derivatives.
The matching L-infinity representative is constructed from those values
and is deliberately not a component of the topology. Each such stratum
is second countable, although the full L-infinity norm space need not be. -/

namespace YangMillsUniqueness.Spatial.BoundedWeakLieTestStratum
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment HilbertCurvature
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
variable {rank : ℕ}

abbrev Ambient (rank : ℕ) (U : Set Domain) :=
  (Fin 4 → Lp (MatrixFiber rank) 2 (domainMeasure U)) ×
    (Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure U))

def Admissible (G : ClosedMatrixGroup rank) (U K : Set Domain) (n : ℕ) (a : Ambient rank U) : Prop :=
  (∀ j, WeakGradient U (a.1 j) (a.2 j)) ∧
  (∀ j, ∀ᵐ x ∂domainMeasure U, ‖a.1 j x‖≤(n : ℝ)) ∧
  (∀ j, ∀ᵐ x ∂domainMeasure U, a.1 j x∈G.lie) ∧
  (∀ j, ∀ᵐ x ∂domainMeasure U, x∉K → a.1 j x=0)

abbrev Test (G : ClosedMatrixGroup rank) (U K : Set Domain) (n : ℕ) :=
  {a : Ambient rank U // Admissible G U K n a}

local instance domain_separable (U : Set Domain) : IsSeparable (domainMeasure U) := by
  change IsSeparable ((volume : Measure Domain).restrict U)
  infer_instance

namespace Test

variable {G : ClosedMatrixGroup rank} {U K : Set Domain} {n : ℕ}
  (P : Test G U K n)

instance : SecondCountableTopology (Test G U K n) := by
  letI : SecondCountableTopology (Lp (MatrixFiber rank) 2 (domainMeasure U)) := Lp.SecondCountableTopology
  letI : SecondCountableTopology (Lp (CoefficientFiber rank) 2 (domainMeasure U)) := Lp.SecondCountableTopology
  letI : SecondCountableTopology (Ambient rank U) := inferInstance
  exact TopologicalSpace.Subtype.secondCountableTopology {a : Ambient rank U | Admissible G U K n a}

def values : Fin 4 → Lp (MatrixFiber rank) 2 (domainMeasure U) := P.val.1

def gradients : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure U) := P.val.2

def two : Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  HilbertArrayLp.assemble (domainMeasure U) 2 P.values

def tensor : Lp (TensorFiber rank) 2 (domainMeasure U) :=
  HilbertArrayLp.assemble (domainMeasure U) 2 P.gradients

theorem weak_gradient (j : Fin 4) : WeakGradient U (P.values j) (P.gradients j) := P.property.1 j

theorem component_bound (j : Fin 4) : ∀ᵐ x ∂domainMeasure U, ‖P.values j x‖≤(n : ℝ) := P.property.2.1 j

theorem mem_lie (j : Fin 4) : ∀ᵐ x ∂domainMeasure U, P.values j x∈G.lie := P.property.2.2.1 j

theorem support (j : Fin 4) : ∀ᵐ x ∂domainMeasure U, x∉K → P.values j x=0 := P.property.2.2.2 j

theorem two_bound : ∀ᵐ x ∂domainMeasure U, ‖P.two x‖≤2*(n : ℝ) := by
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure U) 2 P.values,
    ae_all_iff.mpr P.component_bound] with x hx hb
  change ‖HilbertArrayLp.assemble (domainMeasure U) 2 P.values x‖≤_
  rw [hx]
  exact BoundedCompactOneFormApproximation.norm_array_le (Nat.cast_nonneg n) _ hb

theorem boundedMemLp : MemLp P.two ∞ (domainMeasure U) :=
  memLp_top_of_bound (Lp.aestronglyMeasurable P.two) (2*(n : ℝ)) P.two_bound

def bounded : Lp (CoefficientFiber rank) ∞ (domainMeasure U) := P.boundedMemLp.toLp P.two

theorem bounded_ae : P.bounded =ᵐ[domainMeasure U] P.two := P.boundedMemLp.coeFn_toLp

theorem bounded_bound : ∀ᵐ x ∂domainMeasure U, ‖P.bounded x‖≤2*(n : ℝ) := by
  filter_upwards [P.bounded_ae,P.two_bound] with x he hb
  rwa [he]

theorem continuous_two : Continuous (fun P : Test G U K n => P.two) := by
  apply continuous_iff_continuousAt.mpr
  intro P
  exact HilbertArrayLp.tendsto_assemble (domainMeasure U) 2 (fun j =>
    ((continuous_apply j).comp (continuous_fst.comp continuous_subtype_val)).tendsto P)

theorem continuous_tensor : Continuous (fun P : Test G U K n => P.tensor) := by
  apply continuous_iff_continuousAt.mpr
  intro P
  exact HilbertArrayLp.tendsto_assemble (domainMeasure U) 2 (fun j =>
    ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)).tendsto P)

end Test
end
end YangMillsUniqueness.Spatial.BoundedWeakLieTestStratum
