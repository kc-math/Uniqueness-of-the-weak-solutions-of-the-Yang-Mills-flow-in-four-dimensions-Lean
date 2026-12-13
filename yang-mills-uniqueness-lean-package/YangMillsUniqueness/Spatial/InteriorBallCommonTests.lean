import YangMillsUniqueness.Spatial.SmoothWeakGradient
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-! A genuine countable compact interior exhaustion of a four-ball.
Every closed support in the open ball lies in one constructed compact
member. Countable intersection therefore gives a valid common good set
for all interior supported tests, without an uncountable nullset union. -/

namespace YangMillsUniqueness.Spatial.InteriorBallCommonTests
noncomputable section
open MeasureTheory Geometry Set Filter Metric WeakCoulombAlignment
open scoped Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1200000

def radius (r : ℝ) (n : ℕ) : ℝ := r-r*(1/((n : ℝ)+1))
def compactSet (b : Domain) (r : ℝ) (n : ℕ) : Set Domain := closedBall b (radius r n)

theorem radius_lt {r : ℝ} (hr : 0<r) (n : ℕ) : radius r n<r := by
  dsimp only [radius]
  have hp : 0<r*(1/((n : ℝ)+1)) := by positivity
  linarith

theorem radius_tendsto (r : ℝ) : Tendsto (radius r) atTop (𝓝 r) := by
  unfold radius
  simpa only [mul_zero,sub_zero] using tendsto_const_nhds.sub
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r)

theorem compact (b : Domain) (r : ℝ) (n : ℕ) : IsCompact (compactSet b r n) := isCompact_closedBall _ _

theorem subset {b : Domain} {r : ℝ} (hr : 0<r) (n : ℕ) : compactSet b r n⊆ball b r :=
  closedBall_subset_ball (radius_lt hr n)

theorem exists_superset {b : Domain} {r : ℝ} {K : Set Domain}
    (hK : IsClosed K) (hKB : K⊆ball b r) : ∃ n,K⊆compactSet b r n := by
  obtain ⟨r',hr',hKr'⟩ := exists_lt_subset_ball hK hKB
  obtain ⟨n,hn⟩ := ((tendsto_order.mp (radius_tendsto r)).1 r' hr').exists
  exact ⟨n,hKr'.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall hn.le))⟩

theorem ae_all_tests {α β : Type*} [MeasurableSpace α] (μ : Measure α)
    {b : Domain} {r : ℝ} (hr : 0<r) (support : β → Set Domain)
    (hclosed : ∀ v,IsClosed (support v)) (P : α → β → Prop)
    (h : ∀ K : Set Domain,IsCompact K → K⊆ball b r →
      ∀ᵐ t ∂μ,∀ v,support v⊆K → P t v) :
    ∀ᵐ t ∂μ,∀ v,support v⊆ball b r → P t v := by
  filter_upwards [ae_all_iff.mpr (fun n => h (compactSet b r n) (compact b r n) (subset hr n))] with t ht
  intro v hv
  obtain ⟨n,hn⟩ := exists_superset (hclosed v) hv
  exact ht n v hn

end
end YangMillsUniqueness.Spatial.InteriorBallCommonTests
