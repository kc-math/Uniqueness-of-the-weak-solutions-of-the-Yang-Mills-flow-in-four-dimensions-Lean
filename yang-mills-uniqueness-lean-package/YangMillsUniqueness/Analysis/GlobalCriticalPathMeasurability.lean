import YangMillsUniqueness.Spatial.GlobalSobolevCritical
import YangMillsUniqueness.Analysis.SpatialCriticalPathMeasurability

/-! A genuine strongly measurable global H1 pair has a strongly
measurable SAME global critical L4 representative. The actual closed
global Sobolev graph and its proved bounded embedding are used. No
finite total Euclidean volume or derivative time norm is assumed. -/

namespace YangMillsUniqueness.GlobalCriticalPathMeasurability
noncomputable section
open MeasureTheory Geometry Spatial Set Filter WithLp
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
variable {rank : ℕ} {J : Type*} [MeasurableSpace J]
  (q : J → GlobalSobolevGraph.Value rank) (D : J → GlobalSobolevGraph.Gradient rank)
  (hw : ∀ t,WeakGradient univ (q t) (D t))

def graph (t : J) : GlobalSobolevGraph.Space rank := GlobalSobolevGraph.ofWeakGradient (q t) (D t) (hw t)

theorem graph_stronglyMeasurable (hq : StronglyMeasurable q) (hD : StronglyMeasurable D) :
    StronglyMeasurable (graph q D hw) := by
  borelize (GlobalSobolevGraph.Ambient rank)
  letI : SecondCountableTopology (GlobalSobolevGraph.Value rank) := inferInstance
  letI : SecondCountableTopology (GlobalSobolevGraph.Gradient rank) := inferInstance
  letI : SecondCountableTopology (GlobalSobolevGraph.Ambient rank) := inferInstance
  letI : CompleteSpace (GlobalSobolevGraph.Ambient rank) := inferInstance
  letI : PolishSpace (GlobalSobolevGraph.Ambient rank) := inferInstance
  letI : PolishSpace (GlobalSobolevGraph.Space rank) := GlobalSobolevGraph.graph_isClosed.polishSpace
  have hm : StronglyMeasurable (fun t => toLp 2 (q t,D t)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp_stronglyMeasurable (hq.prodMk hD)
  have hg : Measurable (graph q D hw) := hm.measurable.subtype_mk
  exact hg.stronglyMeasurable

def four (t : J) : Lp (MatrixFiber rank) 4 (volume : Measure Domain) :=
  GlobalSobolevCritical.valueFour (graph q D hw t)

theorem four_stronglyMeasurable (hq : StronglyMeasurable q) (hD : StronglyMeasurable D) :
    StronglyMeasurable (four q D hw) :=
  GlobalSobolevCritical.valueFour.continuous.comp_stronglyMeasurable (graph_stronglyMeasurable q D hw hq hD)

omit [MeasurableSpace J] in
theorem four_ae (t : J) : four q D hw t =ᵐ[volume] q t := GlobalSobolevCritical.valueFour_ae _

omit [MeasurableSpace J] in
theorem norm_four_le (t : J) : ‖four q D hw t‖≤(SmoothBallSobolev.smoothConstant : ℝ)*‖D t‖ :=
  GlobalSobolevCritical.norm_valueFour_le_gradient _

end
end YangMillsUniqueness.GlobalCriticalPathMeasurability
