import YangMillsUniqueness.Spatial.SmoothBoundedNeumannData

/-!
# Smooth zero-normal Lie-valued physical data in the complete graph

The Lie graph restriction is proved from the actual smooth coefficients.
Continuous C1 families enter its inherited graph topology continuously.
The zero normal boundary condition remains an explicit hypothesis.
-/

namespace YangMillsUniqueness.Spatial.SmoothLieNeumannData
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
variable {rank : ℕ} {r : ℝ} (G : ClosedMatrixGroup rank) (hr : 0 < r)

theorem mem_lieGraph (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i))
    (hν : ∀ x ∈ sphere (0 : Domain) r, NormalBallCurrent.normalContraction 0 A x=0)
    (hLie : ∀ x ∈ ball (0 : Domain) r, ∀ i, A x i ∈ G.lie) :
    SmoothBoundedNeumannData.ofSmooth hr A hA hν ∈ BoundedNeumannPerturbationGraph.lieGraph G hr := by
  apply (BoundedNeumannPerturbationGraph.mem_lieGraph_iff G hr _).mpr
  filter_upwards [SmoothBoundedNeumannData.coefficient_ae A hA,
    ae_restrict_mem measurableSet_ball] with x hx hball
  intro i
  change SmoothBoundedNeumannData.coefficient A hA x i ∈ G.lie
  rw [hx]
  exact hLie x hball i

def ofSmooth (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i))
    (hν : ∀ x ∈ sphere (0 : Domain) r, NormalBallCurrent.normalContraction 0 A x=0)
    (hLie : ∀ x ∈ ball (0 : Domain) r, ∀ i, A x i ∈ G.lie) :
    BoundedNeumannPerturbationGraph.LieSpace G hr :=
  ⟨SmoothBoundedNeumannData.ofSmooth hr A hA hν,mem_lieGraph G hr A hA hν hLie⟩

theorem continuous_ofSmooth {X : Type*} [TopologicalSpace X]
    (A : X → MatrixConnection rank) (hA : ∀ t i, ContDiff ℝ 1 (fun x => A t x i))
    (hν : ∀ t x, x ∈ sphere (0 : Domain) r → NormalBallCurrent.normalContraction 0 (A t) x=0)
    (hLie : ∀ t x, x ∈ ball (0 : Domain) r → ∀ i, A t x i ∈ G.lie)
    (hc : Continuous (fun z : X × closedBall (0 : Domain) r => WeakNormalBallGreen.coefficientField (A z.1) z.2.val))
    (hd : Continuous (fun z : X × closedBall (0 : Domain) r => CompactSupportHodge.divergence (A z.1) z.2.val)) :
    Continuous (fun t => ofSmooth G hr (A t) (hA t) (hν t) (hLie t)) :=
  (SmoothBoundedNeumannData.continuous_ofSmooth hr A hA hν hc hd).subtype_mk _

end
end YangMillsUniqueness.Spatial.SmoothLieNeumannData
