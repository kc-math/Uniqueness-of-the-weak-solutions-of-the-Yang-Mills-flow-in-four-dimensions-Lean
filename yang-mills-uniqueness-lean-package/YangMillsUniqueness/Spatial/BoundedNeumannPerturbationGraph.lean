import YangMillsUniqueness.Spatial.NeumannPerturbationGraph
import YangMillsUniqueness.Analysis.FiniteMeasureTop

/-!
# A complete bounded-coefficient physical perturbation graph

The Linfinity coefficient and actual L3 divergence are retained together.
The full-H1 zero-normal identity is imposed by the continuous pullback of
the already constructed Neumann graph. This stronger input topology is
appropriate for smooth physical variations through an existing W1,4
rough gauge; no regularity of such a gauge is assumed in this definition.
-/

namespace YangMillsUniqueness.Spatial.BoundedNeumannPerturbationGraph
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}

abbrev Coefficient (rank : ℕ) (r : ℝ) := Lp (CoefficientFiber rank) ∞ (domainMeasure (ball (0 : Domain) r))
abbrev Ambient (rank : ℕ) (r : ℝ) := Coefficient rank r × NeumannPerturbationGraph.Source rank r

def lowerAndSource : Ambient rank r →L[ℝ] NeumannPerturbationGraph.Ambient rank r :=
  ((FiniteMeasureTop.lower (domainMeasure (ball (0 : Domain) r)) 4).comp
    (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)

def graph : Submodule ℝ (Ambient rank r) :=
  NeumannPerturbationGraph.graph.comap (lowerAndSource (rank := rank) (r := r)).toLinearMap

theorem graph_isClosed : IsClosed (graph (rank := rank) (r := r) : Set (Ambient rank r)) :=
  NeumannPerturbationGraph.graph_isClosed.preimage (lowerAndSource (rank := rank) (r := r)).continuous

abbrev Space (rank : ℕ) (_hr : 0 < r) := graph (rank := rank) (r := r)

instance completeSpace (hr : 0 < r) : CompleteSpace (Space rank hr) :=
  (graph_isClosed (rank := rank) (r := r)).completeSpace_coe

def coefficient (hr : 0 < r) : Space rank hr →L[ℝ] Coefficient rank r :=
  (ContinuousLinearMap.fst ℝ _ _).comp (graph (rank := rank) (r := r)).subtypeL
def source (hr : 0 < r) : Space rank hr →L[ℝ] NeumannPerturbationGraph.Source rank r :=
  (ContinuousLinearMap.snd ℝ _ _).comp (graph (rank := rank) (r := r)).subtypeL

def ordinary (hr : 0 < r) : Space rank hr →L[ℝ] NeumannPerturbationGraph.Space rank hr :=
  ((lowerAndSource (rank := rank) (r := r)).comp (graph (rank := rank) (r := r)).subtypeL).codRestrict
    NeumannPerturbationGraph.graph (fun p => p.property)

theorem ordinary_coefficient_ae (hr : 0 < r) (p : Space rank hr) :
    NeumannPerturbationGraph.coefficient hr (ordinary hr p) =ᵐ[domainMeasure (ball (0 : Domain) r)] coefficient hr p :=
  FiniteMeasureTop.lower_ae _ _ _

@[simp] theorem ordinary_source (hr : 0 < r) (p : Space rank hr) :
    NeumannPerturbationGraph.source hr (ordinary hr p)=source hr p := rfl

def ofPair (hr : 0 < r) (b : Coefficient rank r) (g : NeumannPerturbationGraph.Source rank r)
    (h : ∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
      inner ℝ (FiniteMeasureLp.fourToTwo (domainMeasure (ball (0 : Domain) r))
          (FiniteMeasureTop.lower (domainMeasure (ball (0 : Domain) r)) 4 b))
        (SobolevTraceLinear.graphGradient w) =
      -inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) g)
        (SobolevTraceLinear.graphValue w)) : Space rank hr :=
  ⟨(b,g),(NeumannPerturbationGraph.mem_graph_iff _).mpr h⟩

def lieGraph (G : ClosedMatrixGroup rank) (hr : 0 < r) : Submodule ℝ (Space rank hr) :=
  (NeumannPerturbationGraph.lieGraph G hr).comap (ordinary hr).toLinearMap

theorem lieGraph_isClosed (G : ClosedMatrixGroup rank) (hr : 0 < r) :
    IsClosed (lieGraph G hr : Set (Space rank hr)) :=
  (NeumannPerturbationGraph.lieGraph_isClosed G hr).preimage (ordinary hr).continuous

abbrev LieSpace (G : ClosedMatrixGroup rank) (hr : 0 < r) := lieGraph G hr
instance lie_completeSpace (G : ClosedMatrixGroup rank) (hr : 0 < r) : CompleteSpace (LieSpace G hr) :=
  (lieGraph_isClosed G hr).completeSpace_coe

def lieOrdinary (G : ClosedMatrixGroup rank) (hr : 0 < r) :
    LieSpace G hr →L[ℝ] NeumannPerturbationGraph.LieSpace G hr :=
  ((ordinary hr).comp (lieGraph G hr).subtypeL).codRestrict
    (NeumannPerturbationGraph.lieGraph G hr) (fun p => p.property)

theorem mem_lieGraph_iff (G : ClosedMatrixGroup rank) (hr : 0 < r) (p : Space rank hr) :
    p ∈ lieGraph G hr ↔ ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r),
      ∀ i : Fin 4, coefficient hr p x i ∈ G.lie := by
  change ordinary hr p ∈ NeumannPerturbationGraph.lieGraph G hr ↔ _
  rw [NeumannPerturbationGraph.mem_lieGraph_iff]
  constructor
  · intro h
    filter_upwards [h,ordinary_coefficient_ae hr p] with x hx he
    rw [← he]
    exact hx
  · intro h
    filter_upwards [h,ordinary_coefficient_ae hr p] with x hx he
    rw [he]
    exact hx

end
end YangMillsUniqueness.Spatial.BoundedNeumannPerturbationGraph
