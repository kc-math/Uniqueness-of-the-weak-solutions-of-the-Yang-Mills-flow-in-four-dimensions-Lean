import YangMillsUniqueness.Spatial.WeakLinearCoulombAlignment
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Initial alignment for compact-group-valued weak gauges

An almost-everywhere compact-valued measurable field on a finite-volume
domain belongs to every `Lp` space. We construct the L4 class of the
mean-subtracted relative gauge and then apply the linear Coulomb testing
argument. No L4 representative of that difference is supplied as input.

The compact set may be a compact matrix group; its group laws are not
needed for this analytic reduction. The critical domain inequality,
actual relative weak-gradient equation, and normal Coulomb weak identities
remain explicit hypotheses.
-/

namespace YangMillsUniqueness.Spatial

noncomputable section
open MeasureTheory Set Geometry
open scoped ENNReal Topology

namespace CompactGroupAlignment

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- Compact-valued measurable maps have every integral norm on a finite
measure space; the bound is obtained from compactness, not assumed. -/
theorem memLp_of_ae_mem_compact
    {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} [IsFiniteMeasure μ] {q : X → V} {G : Set V}
    (hq : AEStronglyMeasurable q μ) (hGc : IsCompact G)
    (hG : ∀ᵐ x ∂μ, q x ∈ G) (p : ℝ≥0∞) : MemLp q p μ := by
  obtain ⟨R, hR⟩ := hGc.isBounded.exists_norm_le
  apply MemLp.of_bound hq R
  filter_upwards [hG] with x hx
  exact hR (q x) hx

open WeakCoulombAlignment

/-- Construction of the genuine L4 class of the mean-subtracted field. -/
theorem exists_mean_subtracted_L4
    {rank : ℕ} (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]
    (q : Domain → MatrixFiber rank) {G : Set (MatrixFiber rank)}
    (hq : AEStronglyMeasurable q (domainMeasure U)) (hGc : IsCompact G)
    (hG : ∀ᵐ x ∂domainMeasure U, q x ∈ G) :
    ∃ v : Lp (MatrixFiber rank) 4 (domainMeasure U),
      v =ᵐ[domainMeasure U] fun x => q x - spatialMean U q := by
  have hq4 := memLp_of_ae_mem_compact hq hGc hG 4
  have hv4 : MemLp (fun x => q x - spatialMean U q) 4 (domainMeasure U) :=
    hq4.sub (memLp_const (spatialMean U q))
  exact ⟨hv4.toLp (fun x => q x - spatialMean U q), hv4.coeFn_toLp⟩

/-- Small normal Coulomb gauges with compact-valued relative gauge align
to a constant in that same compact set. The mean-subtracted L4 class is
constructed from compactness and finite volume inside the proof. -/
theorem mean_alignment_of_compact_valued_gauge
    {rank : ℕ} (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]
    (q : Domain → MatrixFiber rank)
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (A₁ A₂ : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (hq : SobolevTest U q D)
    (hrelative : ∀ᵐ x ∂domainMeasure U, ∀ i,
      D x i = q x * A₂ x i - A₁ x i * q x)
    (hs₁ : ∀ᵐ x ∂domainMeasure U, ∀ i, MatrixFiber.transpose (A₁ x i) = -A₁ x i)
    (hs₂ : ∀ᵐ x ∂domainMeasure U, ∀ i, MatrixFiber.transpose (A₂ x i) = -A₂ x i)
    (hC₁ : WeakNormalCoulomb U A₁) (hC₂ : WeakNormalCoulomb U A₂)
    {C : ℝ} (hPS : CriticalPoincareSobolev (rank := rank) U C)
    (hsmall : C * (‖A₁‖ + ‖A₂‖) < 1)
    {G : Set (MatrixFiber rank)} (hGc : IsCompact G)
    (hG : ∀ᵐ x ∂domainMeasure U, q x ∈ G)
    (hμ : domainMeasure U ≠ 0) :
    D = 0 ∧ q =ᵐ[domainMeasure U] (fun _ => spatialMean U q) ∧ spatialMean U q ∈ G := by
  obtain ⟨v, hv⟩ := exists_mean_subtracted_L4 U q hq.function_memLp.aestronglyMeasurable hGc hG
  exact mean_alignment_of_linear_coulomb_tests U q D A₁ A₂ v hq hv hrelative
    hs₁ hs₂ hC₁ hC₂ hPS hsmall hG hμ

end CompactGroupAlignment
end
end YangMillsUniqueness.Spatial
