import YangMillsUniqueness.Spatial.BoundedGaugeConjugationData
import YangMillsUniqueness.Spatial.BoundedGaugeConjugationTests
import YangMillsUniqueness.Spatial.NonlinearCoulombConnection

/-!
# The actual normal-divergence graph survives a rough gauge

The product-rule source of bounded physical data is identified using every
full H1 test. The resulting map into the actual L4/L3 Neumann graph is a
bounded linear map, hence continuous in the graph norm. The fixed fields
need only bounded values and genuine L4 weak gradients.
-/

namespace YangMillsUniqueness.Spatial.BoundedGaugeConjugationGraph
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BoundedGaugeConjugationData BoundedGaugeConjugationTests
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (hr : 0 < r)

theorem source_pairing (T S : Field rank r) (g : NeumannPerturbationGraph.Source rank r)
    (w : SobolevTraceLinear.Space rank (0 : Domain) r) :
    inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) g)
      (SobolevTraceLinear.graphValue (pullTest 0 hr T S w)) =
    inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (sourceTerm T S g))
      (SobolevTraceLinear.graphValue w) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r)) g,
    FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r)) (sourceTerm T S g),
    sourceTerm_ae T S g,pullTest_value_ae 0 hr T S w] with x hg hs hp hQ
  rw [hg,hs,hp,hQ]
  exact NonlinearCoulombConnection.inner_transposed_product _ _ _ _

theorem variational (T S : Field rank r) (p : BoundedNeumannPerturbationGraph.Space rank hr)
    (w : SobolevTraceLinear.Space rank (0 : Domain) r) :
    inner ℝ (FiniteMeasureLp.fourToTwo (domainMeasure (ball (0 : Domain) r))
        (flux T S (BoundedNeumannPerturbationGraph.coefficient hr p)))
      (SobolevTraceLinear.graphGradient w) =
    -inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r))
        (cross T S (BoundedNeumannPerturbationGraph.coefficient hr p)+
          sourceTerm T S (BoundedNeumannPerturbationGraph.source hr p)))
      (SobolevTraceLinear.graphValue w) := by
  let b := BoundedNeumannPerturbationGraph.coefficient hr p
  let g := BoundedNeumannPerturbationGraph.source hr p
  let Q := pullTest 0 hr T S w
  let b2 := FiniteMeasureLp.fourToTwo (domainMeasure (ball (0 : Domain) r))
    (FiniteMeasureTop.lower (domainMeasure (ball (0 : Domain) r)) 4 b)
  let f2 := FiniteMeasureLp.fourToTwo (domainMeasure (ball (0 : Domain) r)) (flux T S b)
  have hb2 : b2 =ᵐ[domainMeasure (ball (0 : Domain) r)] b :=
    (FiniteMeasureLp.fourToTwo_ae _ _).trans (FiniteMeasureTop.lower_ae _ _ _)
  have hf2 : f2 =ᵐ[domainMeasure (ball (0 : Domain) r)] flux T S b := FiniteMeasureLp.fourToTwo_ae _ _
  have hpoint : (fun x => inner ℝ (b2 x) (SobolevTraceLinear.graphGradient Q x)) =ᵐ[domainMeasure (ball (0 : Domain) r)]
      fun x => inner ℝ (f2 x) (SobolevTraceLinear.graphGradient w x)+
        inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (cross T S b) x)
          (SobolevTraceLinear.graphValue w x) := by
    filter_upwards [hb2,hf2,pullTest_gradient_ae 0 hr T S w,flux_ae T S b,
      FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r)) (cross T S b),
      cross_ae T S b] with x hb hf hQ hflux hl hc
    rw [hb,hf]
    dsimp only [Q]
    simp only [PiLp.inner_apply]
    simp_rw [hQ,inner_add_right,NonlinearCoulombConnection.inner_transposed_product,hflux]
    rw [hl,hc,sum_inner]
    simp only [inner_add_left]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc (T.value x) (b x i) (S.gradient x i)]
    ring
  have he : inner ℝ b2 (SobolevTraceLinear.graphGradient Q) =
      inner ℝ f2 (SobolevTraceLinear.graphGradient w)+
        inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (cross T S b))
          (SobolevTraceLinear.graphValue w) := by
    rw [L2.inner_def,L2.inner_def,L2.inner_def,
      ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
    exact integral_congr_ae hpoint
  have hz := NeumannPerturbationGraph.variational hr (BoundedNeumannPerturbationGraph.ordinary hr p) Q
  change inner ℝ b2 (SobolevTraceLinear.graphGradient Q) =
    -inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) g)
      (SobolevTraceLinear.graphValue Q) at hz
  rw [he,source_pairing hr T S g w] at hz
  change inner ℝ f2 (SobolevTraceLinear.graphGradient w) = _
  rw [map_add,inner_add_left]
  linarith

def ambient (T S : Field rank r) : BoundedNeumannPerturbationGraph.Space rank hr →L[ℝ]
    NeumannPerturbationGraph.Ambient rank r :=
  ((flux T S).comp (BoundedNeumannPerturbationGraph.coefficient hr)).prod
    ((cross T S).comp (BoundedNeumannPerturbationGraph.coefficient hr)+
      (sourceTerm T S).comp (BoundedNeumannPerturbationGraph.source hr))

def conjugation (T S : Field rank r) : BoundedNeumannPerturbationGraph.Space rank hr →L[ℝ]
    NeumannPerturbationGraph.Space rank hr :=
  (ambient hr T S).codRestrict NeumannPerturbationGraph.graph
    (fun p => (NeumannPerturbationGraph.mem_graph_iff _).mpr (variational hr T S p))

theorem conjugation_coefficient_ae (T S : Field rank r) (p : BoundedNeumannPerturbationGraph.Space rank hr) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i,
      NeumannPerturbationGraph.coefficient hr (conjugation hr T S p) x i =
        T.value x*BoundedNeumannPerturbationGraph.coefficient hr p x i*S.value x := flux_ae T S _

theorem conjugation_source_ae (T S : Field rank r) (p : BoundedNeumannPerturbationGraph.Space rank hr) :
    NeumannPerturbationGraph.source hr (conjugation hr T S p) =ᵐ[domainMeasure (ball (0 : Domain) r)]
      fun x => (∑ i : Fin 4,
        (T.gradient x i*BoundedNeumannPerturbationGraph.coefficient hr p x i*S.value x+
        T.value x*(BoundedNeumannPerturbationGraph.coefficient hr p x i*S.gradient x i)))+
        T.value x*BoundedNeumannPerturbationGraph.source hr p x*S.value x := by
  filter_upwards [Lp.coeFn_add (cross T S (BoundedNeumannPerturbationGraph.coefficient hr p))
      (sourceTerm T S (BoundedNeumannPerturbationGraph.source hr p)),
    cross_ae T S (BoundedNeumannPerturbationGraph.coefficient hr p),
    sourceTerm_ae T S (BoundedNeumannPerturbationGraph.source hr p)] with x ha hc hs
  exact ha.trans (congrArg₂ (· + ·) hc hs)

end
end YangMillsUniqueness.Spatial.BoundedGaugeConjugationGraph
