import YangMillsUniqueness.Analysis.GlobalCriticalPathMeasurability
import YangMillsUniqueness.Analysis.BochnerL2Energy

/-! Actual L2 time classes in the closed global H1 graph are built from
the SAME value and gradient time classes, with an exact energy identity.
No finite total spatial volume or time derivative is assumed. -/

namespace YangMillsUniqueness.GlobalSobolevTime
noncomputable section
open MeasureTheory Geometry Spatial Set Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {J : Type*} [MeasurableSpace J] {ν : Measure J}
  (q : J → GlobalSobolevGraph.Value rank) (D : J → GlobalSobolevGraph.Gradient rank)
  (hw : ∀ t,WeakGradient univ (q t) (D t))
  (hq : StronglyMeasurable q) (hD : StronglyMeasurable D)
  (hqt : MemLp q 2 ν) (hDt : MemLp D 2 ν)

omit [MeasurableSpace J] in
theorem graph_norm_sq (t : J) :
    ‖GlobalCriticalPathMeasurability.graph q D hw t‖^2 = ‖q t‖^2+‖D t‖^2 :=
  GlobalSobolevGraph.norm_sq _

include hq hD hqt hDt in
theorem graph_memLp : MemLp (GlobalCriticalPathMeasurability.graph q D hw) 2 ν := by
  apply (memLp_two_iff_integrable_sq_norm
    (GlobalCriticalPathMeasurability.graph_stronglyMeasurable q D hw hq hD).aestronglyMeasurable).mpr
  have hi := hqt.norm.integrable_sq.add hDt.norm.integrable_sq
  simpa only [graph_norm_sq q D hw, Pi.add_def] using hi

def graphClass : Lp (GlobalSobolevGraph.Space rank) 2 ν :=
  (graph_memLp q D hw hq hD hqt hDt).toLp (GlobalCriticalPathMeasurability.graph q D hw)

theorem graphClass_ae : graphClass q D hw hq hD hqt hDt =ᵐ[ν]
    GlobalCriticalPathMeasurability.graph q D hw := MemLp.coeFn_toLp _

theorem norm_graphClass_sq (Q : Lp (GlobalSobolevGraph.Value rank) 2 ν)
    (P : Lp (GlobalSobolevGraph.Gradient rank) 2 ν)
    (hQ : Q =ᵐ[ν] q) (hP : P =ᵐ[ν] D) :
    ‖graphClass q D hw hq hD hqt hDt‖^2 = ‖Q‖^2+‖P‖^2 := by
  rw [←BochnerL2Energy.integral_eq_norm_sq _ _ (graphClass_ae q D hw hq hD hqt hDt)]
  simp_rw [graph_norm_sq q D hw]
  rw [integral_add hqt.norm.integrable_sq hDt.norm.integrable_sq,
    BochnerL2Energy.integral_eq_norm_sq Q q hQ,
    BochnerL2Energy.integral_eq_norm_sq P D hP]

end
end YangMillsUniqueness.GlobalSobolevTime
