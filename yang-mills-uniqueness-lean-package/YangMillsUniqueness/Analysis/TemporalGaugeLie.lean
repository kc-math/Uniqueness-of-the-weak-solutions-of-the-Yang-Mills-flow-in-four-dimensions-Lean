import YangMillsUniqueness.Analysis.BochnerPrimitiveDerivative
import YangMillsUniqueness.Analysis.LpClosedGroupTangent
import YangMillsUniqueness.Analysis.DiscreteTemporalRegularity

/-!
# Lie identification for the same constructed temporal velocity

The actual spatial L2 Bochner primitive has its given velocity as a
strong derivative at almost every interior time. At each such time the
group-secant argument identifies S-transpose times that velocity with
the actual group Lie algebra almost everywhere in space. Spatial null
sets may depend on time; no uncountable intersection is used.
-/

namespace YangMillsUniqueness.TemporalGaugeLie

noncomputable section
open MeasureTheory Geometry Filter Set
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {rank : ℕ}
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem ae_logarithmicDerivative_of_primitive (G : ClosedMatrixGroup rank)
    {a b : ℝ} {S : ℝ → Lp (MatrixFiber rank) 2 μ} {S₀ : Lp (MatrixFiber rank) 2 μ}
    (v : Lp (Lp (MatrixFiber rank) 2 μ) 2 volume)
    (hprimitive : ∀ t ∈ Icc a b, S t-S₀ = ∫ u in a..t, v u)
    (hG : ∀ t, ∀ᵐ x ∂μ, S t x ∈ G.carrier) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt S (v t) t ∧
      ∀ᵐ x ∂μ, MatrixFiber.transpose (S t x)*v t x ∈ G.lie := by
  filter_upwards [BochnerPrimitiveDerivative.ae_hasDerivAt_of_primitive v hprimitive] with t ht
  exact ⟨ht, LpClosedGroupTangent.logarithmicDerivative_mem_lie G ht hG⟩

/-- Apply the time-tangency theorem to the exact subtype path and velocity
returned by the discrete compactness construction, keeping its extension. -/
theorem ae_logarithmicDerivative_of_subtype_primitive (G : ClosedMatrixGroup rank)
    {T : ℝ} (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, Lp (MatrixFiber rank) 2 μ))
    (S₀ : Lp (MatrixFiber rank) 2 μ)
    (v : Lp (Lp (MatrixFiber rank) 2 μ) 2 volume)
    (hf₀ : f ⟨0, le_rfl, hT⟩ = S₀)
    (hG : ∀ t, ∀ᵐ x ∂μ, f t x ∈ G.carrier)
    (hprimitive : ∀ t : Icc (0 : ℝ) T, f t-S₀ = ∫ u in 0..(t : ℝ), v u) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      HasDerivAt (DiscreteTemporalRegularity.extendPath f S₀) (v t) t ∧
      ∀ᵐ x ∂μ, MatrixFiber.transpose (DiscreteTemporalRegularity.extendPath f S₀ t x)*v t x ∈ G.lie := by
  apply ae_logarithmicDerivative_of_primitive G v
  · intro t ht
    simpa only [DiscreteTemporalRegularity.extendPath_of_mem f S₀ t ht] using hprimitive ⟨t, ht⟩
  · intro t
    by_cases ht : t ∈ Icc 0 T
    · simpa only [DiscreteTemporalRegularity.extendPath_of_mem f S₀ t ht] using hG ⟨t, ht⟩
    · rw [DiscreteTemporalRegularity.extendPath_of_notMem f S₀ t ht]
      simpa only [hf₀] using hG ⟨0, le_rfl, hT⟩

end
end YangMillsUniqueness.TemporalGaugeLie
