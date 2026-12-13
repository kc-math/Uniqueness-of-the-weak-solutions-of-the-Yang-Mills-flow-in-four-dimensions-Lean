import YangMillsUniqueness.Spatial.SmoothBallMultiplier

/-! Actual Lp realizations of continuous fields on finite-measure open
coordinate patches with compact closure. The essential bound is derived
from compactness; no function bound is supplied. -/

namespace YangMillsUniqueness.Spatial.CompactClosureContinuousLp
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1200000
variable {V : Type*} [NormedAddCommGroup V] [SecondCountableTopology V]
  {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]

theorem memLp (hU : MeasurableSet U) (hK : IsCompact (closure U))
    (p : ℝ≥0∞) (f : Domain → V) (hf : Continuous f) : MemLp f p (domainMeasure U) := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable B
  filter_upwards [self_mem_ae_restrict hU] with x hx
  exact hB x (subset_closure hx)

def value (hU : MeasurableSet U) (hK : IsCompact (closure U))
    (p : ℝ≥0∞) (f : Domain → V) (hf : Continuous f) : Lp V p (domainMeasure U) :=
  (memLp hU hK p f hf).toLp f

theorem value_ae (hU : MeasurableSet U) (hK : IsCompact (closure U))
    (p : ℝ≥0∞) (f : Domain → V) (hf : Continuous f) :
    value hU hK p f hf =ᵐ[domainMeasure U] f := MemLp.coeFn_toLp _

end
end YangMillsUniqueness.Spatial.CompactClosureContinuousLp
