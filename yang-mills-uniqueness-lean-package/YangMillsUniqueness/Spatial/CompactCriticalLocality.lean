import YangMillsUniqueness.Spatial.CompactH1Locality
import YangMillsUniqueness.Spatial.WeakBallCritical
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Critical L4 integrability on a compact window follows from actual
H1 representatives on neighborhoods of every compact point. The target
window need not have regular boundary. No ball shape of a previously
chosen arbitrary compact patch is inferred. -/

namespace YangMillsUniqueness.Spatial.CompactCriticalLocality
noncomputable section
open MeasureTheory Geometry Set Filter Metric
open WeakCoulombAlignment HilbertCurvature
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {K U : Set Domain}

theorem ball_oneForm_memLp_four (c : Domain) {r : ℝ} (hr : 0<r)
    (z : OneFormH1Space.Space (rank := rank) (ball c r)) :
    MemLp (OneFormH1Space.value (ball c r) z) 4 (domainMeasure (ball c r)) := by
  apply MemLp.of_eval_piLp
  intro a
  apply (memLp_congr_ae
    (WeakSobolevClosed.coefficientProjection_ae (ball c r) a (OneFormH1Space.value (ball c r) z))).mp
  exact WeakBallCritical.memLp_four c hr
    (WeakSobolevClosed.coefficientProjection (ball c r) a (OneFormH1Space.value (ball c r) z))
    (OneFormH1Space.row (ball c r) a (OneFormH1Space.derivative (ball c r) z))
    (OneFormH1Space.weakGradient (ball c r) z a)

theorem memLp_four_of_local_balls {V : Type*} [NormedAddCommGroup V]
    (hK : IsCompact K) (hUK : U⊆K) (q : Domain → V)
    (hm : AEStronglyMeasurable q (domainMeasure U))
    (h : ∀ x∈K, ∃ r : ℝ, 0<r ∧ MemLp q 4 (domainMeasure (ball x r))) :
    MemLp q 4 (domainMeasure U) := by
  have hi : LocallyIntegrableOn (fun x => ‖q x‖^4) K (volume : Measure Domain) := by
    intro x hx
    obtain ⟨r,hr,hq⟩ := h x hx
    exact ⟨ball x r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr),
      hq.integrable_norm_pow (by norm_num : (4 : ℕ)≠0)⟩
  have hg : Integrable (fun x => ‖q x‖^4) (domainMeasure U) :=
    (hi.integrableOn_isCompact hK).mono_set hUK
  apply (integrable_norm_rpow_iff hm (by norm_num : (4 : ℝ≥0∞)≠0) (by norm_num)).mp
  convert hg using 1
  norm_num

theorem oneForm_memLp_four_of_local_balls (hK : IsCompact K) (hU : IsOpen U) (hUK : U⊆K)
    [IsFiniteMeasure (domainMeasure U)] (q : Domain → CoefficientFiber rank)
    (h : ∀ x∈K, ∃ r : ℝ, 0<r ∧ ∃ z : OneFormH1Space.Space (rank := rank) (ball x r),
      OneFormH1Space.value (ball x r) z =ᵐ[domainMeasure (ball x r)] q) :
    MemLp q 4 (domainMeasure U) := by
  obtain ⟨z,hz⟩ := CompactH1Locality.exists_oneForm_of_local_balls hK hU hUK q h
  apply memLp_four_of_local_balls hK hUK q ((Lp.aestronglyMeasurable _).congr hz)
  intro x hx
  obtain ⟨r,hr,v,hv⟩ := h x hx
  exact ⟨r,hr,(memLp_congr_ae hv).mp (ball_oneForm_memLp_four x hr v)⟩

end
end YangMillsUniqueness.Spatial.CompactCriticalLocality
