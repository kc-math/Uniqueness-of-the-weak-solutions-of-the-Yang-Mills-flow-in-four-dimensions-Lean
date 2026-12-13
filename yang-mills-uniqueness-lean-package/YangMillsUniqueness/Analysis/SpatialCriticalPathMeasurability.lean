import YangMillsUniqueness.Analysis.TimeSobolevInhomogeneous
import YangMillsUniqueness.Analysis.UnboundedSpatialGradientMeasurability

/-! A strongly measurable genuine spatial H1 graph has a strongly
measurable actual critical L4 representative. The existing proved graph
embedding is used directly. Neither a uniform bound nor time L2
integrability of the gradient is required for this measurability result. -/

namespace YangMillsUniqueness.SpatialCriticalPathMeasurability
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter WithLp
open WeakCoulombAlignment WeakSobolevClosed
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {ι : Type*} [MeasurableSpace ι] (b : Domain) {r : ℝ} (hr : 0<r)
  (q : ι → Lp (MatrixFiber rank) 2 (domainMeasure (ball b r)))
  (D : ι → Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))
  (hw : ∀ t,WeakGradient (ball b r) (q t) (D t))

theorem stronglyMeasurable_bilinear {X Y Z J : Type*} [MeasurableSpace J]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (B : X →L[ℝ] Y →L[ℝ] Z)
    {a : J → X} {F : J → Y} (ha : StronglyMeasurable a) (hF : StronglyMeasurable F) :
    StronglyMeasurable (fun t => B (a t) (F t)) := B.continuous₂.comp_stronglyMeasurable (ha.prodMk hF)

def graph (t : ι) : weakGraph (rank := rank) (ball b r) :=
  ⟨toLp 2 (q t,D t),(mem_weakGraph_iff _ _).mpr (hw t)⟩

theorem graph_stronglyMeasurable (hq : StronglyMeasurable q) (hD : StronglyMeasurable D) :
    StronglyMeasurable (graph b q D hw) := by
  borelize (Ambient (rank := rank) (ball b r))
  letI : SecondCountableTopology (Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))) := inferInstance
  letI : SecondCountableTopology (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) := inferInstance
  letI : SecondCountableTopology (Ambient (rank := rank) (ball b r)) := inferInstance
  letI : CompleteSpace (Ambient (rank := rank) (ball b r)) := inferInstance
  letI : PolishSpace (Ambient (rank := rank) (ball b r)) := inferInstance
  letI : PolishSpace (weakGraph (rank := rank) (ball b r)) := (weakGraph_isClosed (ball b r)).polishSpace
  have hm : StronglyMeasurable (fun t => toLp 2 (q t,D t)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp_stronglyMeasurable (hq.prodMk hD)
  have hg : Measurable (graph b q D hw) := hm.measurable.subtype_mk
  exact hg.stronglyMeasurable

def four (t : ι) : Lp (MatrixFiber rank) 4 (domainMeasure (ball b r)) :=
  TimeSobolevInhomogeneous.fourL b hr (graph b q D hw t)

omit [MeasurableSpace ι] in
theorem four_ae (t : ι) : four b hr q D hw t =ᵐ[domainMeasure (ball b r)] q t :=
  TimeSobolevInhomogeneous.four_ae b hr (graph b q D hw t)

theorem four_stronglyMeasurable (hq : StronglyMeasurable q) (hD : StronglyMeasurable D) :
    StronglyMeasurable (four b hr q D hw) :=
  (TimeSobolevInhomogeneous.fourL b hr).continuous.comp_stronglyMeasurable (graph_stronglyMeasurable b q D hw hq hD)

omit [MeasurableSpace ι] in
theorem norm_four_le (t : ι) : ‖four b hr q D hw t‖≤
    (SmoothBallSobolev.smoothConstant : ℝ)*(‖D t‖+(2/r)*‖q t‖) :=
  WeakBallCritical.norm_valueFour_le b hr (q t) (D t) (hw t)

end
end YangMillsUniqueness.SpatialCriticalPathMeasurability
