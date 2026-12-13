import YangMillsUniqueness.Spatial.BoundedGaugeConjugationGraph

/-!
# Lie-valued bounded physical perturbations through an actual rough gauge

An actual group-valued bounded W1,4 field conjugates the closed bounded
zero-normal physical graph into the actual Lie-valued L4/L3 Neumann
graph. Source membership is derived from the same weak divergence,
not imposed on the product-rule formula. The map is bounded linear.
-/

namespace YangMillsUniqueness.Spatial.BoundedGaugeConjugationLie
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BoundedGaugeConjugationData
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (G : ClosedMatrixGroup rank) (hr : 0 < r)

theorem coefficient_mem (S : Field rank r)
    (hS : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), S.value x ∈ G.carrier)
    (p : BoundedNeumannPerturbationGraph.LieSpace G hr) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4,
      NeumannPerturbationGraph.coefficient hr
        (BoundedGaugeConjugationGraph.conjugation hr (BoundedCriticalGaugeField.transpose S) S p.val) x i ∈ G.lie := by
  have hb := (BoundedNeumannPerturbationGraph.mem_lieGraph_iff G hr p.val).mp p.property
  filter_upwards [BoundedGaugeConjugationGraph.conjugation_coefficient_ae hr
      (BoundedCriticalGaugeField.transpose S) S p.val,
    BoundedCriticalGaugeField.transpose_value_ae S,hS,hb] with x hc hT hG hb
  intro i
  rw [hc i,hT]
  simpa only [ClosedMatrixGroup.conjugate,MatrixFiber.transpose_transpose] using G.conjugate_mem (G.transpose_mem hG) (hb i)

def ambient (S : Field rank r) : BoundedNeumannPerturbationGraph.LieSpace G hr →L[ℝ]
    NeumannPerturbationGraph.Space rank hr :=
  (BoundedGaugeConjugationGraph.conjugation hr (BoundedCriticalGaugeField.transpose S) S).comp
    (BoundedNeumannPerturbationGraph.lieGraph G hr).subtypeL

def conjugation (S : Field rank r)
    (hS : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), S.value x ∈ G.carrier) :
    BoundedNeumannPerturbationGraph.LieSpace G hr →L[ℝ] NeumannPerturbationGraph.LieSpace G hr :=
  (ambient G hr S).codRestrict (NeumannPerturbationGraph.lieGraph G hr)
    (fun p => (NeumannPerturbationGraph.mem_lieGraph_iff G hr _).mpr (coefficient_mem G hr S hS p))

theorem conjugation_value (S : Field rank r)
    (hS : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), S.value x ∈ G.carrier)
    (p : BoundedNeumannPerturbationGraph.LieSpace G hr) :
    (conjugation G hr S hS p).val =
      BoundedGaugeConjugationGraph.conjugation hr (BoundedCriticalGaugeField.transpose S) S p.val := rfl

theorem conjugation_continuous (S : Field rank r)
    (hS : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), S.value x ∈ G.carrier) :
    Continuous (conjugation G hr S hS) := (conjugation G hr S hS).continuous

theorem conjugation_coefficient_ae (S : Field rank r)
    (hS : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), S.value x ∈ G.carrier)
    (p : BoundedNeumannPerturbationGraph.LieSpace G hr) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4,
      NeumannPerturbationGraph.lieCoefficient G hr (conjugation G hr S hS p) x i =
        MatrixFiber.transpose (S.value x)*BoundedNeumannPerturbationGraph.coefficient hr p.val x i*S.value x := by
  filter_upwards [BoundedGaugeConjugationGraph.conjugation_coefficient_ae hr
      (BoundedCriticalGaugeField.transpose S) S p.val,
    BoundedCriticalGaugeField.transpose_value_ae S] with x hc hT
  intro i
  exact (hc i).trans (congrArg (fun T : MatrixFiber rank =>
    T*BoundedNeumannPerturbationGraph.coefficient hr p.val x i*S.value x) hT)

theorem conjugation_source_ae (S : Field rank r)
    (hS : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), S.value x ∈ G.carrier)
    (p : BoundedNeumannPerturbationGraph.LieSpace G hr) :
    (NeumannPerturbationGraph.lieSource G hr (conjugation G hr S hS p)).val.val
      =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x =>
        (∑ i : Fin 4,
          (MatrixFiber.transpose (S.gradient x i)*BoundedNeumannPerturbationGraph.coefficient hr p.val x i*S.value x+
            MatrixFiber.transpose (S.value x)*(BoundedNeumannPerturbationGraph.coefficient hr p.val x i*S.gradient x i)))+
          MatrixFiber.transpose (S.value x)*BoundedNeumannPerturbationGraph.source hr p.val x*S.value x := by
  filter_upwards [BoundedGaugeConjugationGraph.conjugation_source_ae hr
      (BoundedCriticalGaugeField.transpose S) S p.val,
    BoundedCriticalGaugeField.transpose_value_ae S,
    BoundedCriticalGaugeField.transpose_gradient_ae S] with x hc hT hD
  have hDi (i : Fin 4) : (BoundedCriticalGaugeField.transpose S).gradient x i =
      MatrixFiber.transpose (S.gradient x i) := congrArg (fun v : CoefficientFiber rank => v i) hD
  exact hc.trans (by simp only [hT,hDi])

theorem conjugation_source_mem (S : Field rank r)
    (hS : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), S.value x ∈ G.carrier)
    (p : BoundedNeumannPerturbationGraph.LieSpace G hr) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r),
      (NeumannPerturbationGraph.lieSource G hr (conjugation G hr S hS p)).val.val x ∈ G.lie :=
  LieNeumannSpaces.source_mem G _

theorem ofNode_mem (P : DiscreteRelativeGenerator.Node G (0 : Domain) r)
    (A : NeumannPerturbationGraph.Coefficient rank r)
    (hA : A =ᵐ[domainMeasure (ball (0 : Domain) r)] P.physical) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), (BoundedCriticalGaugeField.ofNode P A hA).value x ∈ G.carrier := by
  filter_upwards [BoundedCriticalGaugeField.ofNode_value_ae P A hA,P.gauge.property] with x he hG
  rw [he]
  exact hG

def ofNode (P : DiscreteRelativeGenerator.Node G (0 : Domain) r)
    (A : NeumannPerturbationGraph.Coefficient rank r)
    (hA : A =ᵐ[domainMeasure (ball (0 : Domain) r)] P.physical) :
    BoundedNeumannPerturbationGraph.LieSpace G hr →L[ℝ] NeumannPerturbationGraph.LieSpace G hr :=
  conjugation G hr (BoundedCriticalGaugeField.ofNode P A hA) (ofNode_mem G P A hA)

theorem ofNode_coefficient_ae (P : DiscreteRelativeGenerator.Node G (0 : Domain) r)
    (A : NeumannPerturbationGraph.Coefficient rank r)
    (hA : A =ᵐ[domainMeasure (ball (0 : Domain) r)] P.physical)
    (p : BoundedNeumannPerturbationGraph.LieSpace G hr) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4,
      NeumannPerturbationGraph.lieCoefficient G hr (ofNode G hr P A hA p) x i =
        MatrixFiber.transpose (P.gauge.val x)*BoundedNeumannPerturbationGraph.coefficient hr p.val x i*P.gauge.val x := by
  filter_upwards [conjugation_coefficient_ae G hr (BoundedCriticalGaugeField.ofNode P A hA)
      (ofNode_mem G P A hA) p,BoundedCriticalGaugeField.ofNode_value_ae P A hA] with x hc he
  intro i
  exact (hc i).trans (by rw [he])

end
end YangMillsUniqueness.Spatial.BoundedGaugeConjugationLie
