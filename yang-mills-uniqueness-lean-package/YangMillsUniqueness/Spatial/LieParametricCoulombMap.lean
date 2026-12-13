import YangMillsUniqueness.Spatial.ParametricCoulombNeumann
import YangMillsUniqueness.Spatial.LieNeumannCoulombMap
import YangMillsUniqueness.Spatial.ParametricCoulombDerivative

/-!
# The actual joint Lie-valued Coulomb map

Only the varying connection is prescribed to be Lie valued. The same
full weak divergence identity proves that the literal source is Lie
valued. The complete compatible Lie target receives the actual map,
and an explicitly verified projection proves its joint analyticity.
-/

namespace YangMillsUniqueness.Spatial.LieParametricCoulombMap
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdNeumannOperator LieNeumannSpaces
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (G : ClosedMatrixGroup rank) (hr : 0 < r)

abbrev Joint (G : ClosedMatrixGroup rank) (hr : 0 < r) :=
  NeumannPerturbationGraph.LieSpace G hr × LieX G hr

def ambientJoint : Joint G hr →L[ℝ] ParametricCoulombNeumann.Joint rank hr :=
  (NeumannPerturbationGraph.lieInclusion G hr).prodMap (lieDomain G hr).subtypeL

theorem gaugeFlux_mem (a : NonlinearCoulombData.Coefficient rank 0 r)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (q : Joint G hr) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4,
      ParametricCoulombNeumann.gaugeFlux hr a (ambientJoint G hr q) x i ∈ G.lie := by
  have ha' : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4,
      (a+ParametricCoulombNeumann.coefficient (rank := rank) hr (ambientJoint G hr q)) x i ∈ G.lie := by
    filter_upwards [haLie,NeumannPerturbationGraph.coefficient_mem G hr q.1,
      Lp.coeFn_add a (ParametricCoulombNeumann.coefficient (rank := rank) hr (ambientJoint G hr q))]
        with x ha hb hs
    intro i
    rw [hs]
    exact G.lie.add_mem (ha i) (hb i)
  have h := NonlinearCoulombLie.gaugeFlux_mem hr G _ ha'
    (ParametricCoulombNeumann.potential (rank := rank) hr (ambientJoint G hr q)) (value_mem G hr q.2)
  exact (ParametricCoulombNeumann.gaugeFlux_eq hr a (ambientJoint G hr q)).symm ▸ h

theorem raw_mem (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (q : Joint G hr) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r),
      ParametricCoulombNeumann.raw hr a (ambientJoint G hr q) x ∈ G.lie := by
  let f := FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r))
    (ParametricCoulombNeumann.raw hr a (ambientJoint G hr q))
  have hd := WeakDivergence.congr_ae
    (ParametricCoulombNeumann.hasDivergence hr a ha (ambientJoint G hr q))
    (EventuallyEq.refl _ _)
    (FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r))
      (ParametricCoulombNeumann.raw hr a (ambientJoint G hr q))).symm
  have hm := WeakDivergenceSubspace.source_mem isOpen_ball G.lie
    (ParametricCoulombNeumann.gaugeFlux hr a (ambientJoint G hr q)) f hd
    (gaugeFlux_mem G hr a haLie q)
  filter_upwards [hm,FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r))
    (ParametricCoulombNeumann.raw hr a (ambientJoint G hr q))] with x hx he
  change f x ∈ G.lie at hx
  rw [he] at hx
  exact hx

def constraint (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (q : Joint G hr) : LieY G r :=
  ⟨ParametricCoulombNeumann.constraint hr a ha (ambientJoint G hr q),
    (mem_lieForcing_iff G _).mpr (raw_mem G hr a ha haLie q)⟩

theorem constraint_value (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (q : Joint G hr) :
    (constraint G hr a ha haLie q).val.val =
      ParametricCoulombNeumann.raw hr a (ambientJoint G hr q) := rfl

theorem constraint_eq_project (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (q : Joint G hr) :
    constraint G hr a ha haLie q = sourceProjection G
      (ParametricCoulombNeumann.constraint hr a ha (ambientJoint G hr q)) := by
  apply Subtype.ext
  exact (sourceProjection_eq_self G _ (constraint G hr a ha haLie q).property).symm

theorem analytic (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (q : Joint G hr) : AnalyticAt ℝ (constraint G hr a ha haLie) q := by
  have hc := (ParametricCoulombNeumann.analytic hr a ha (ambientJoint G hr q)).comp
    ((ambientJoint G hr).analyticAt q)
  have hp := ((sourceProjection (r := r) G).analyticAt
    (ParametricCoulombNeumann.constraint hr a ha (ambientJoint G hr q))).comp
      (f := fun q => ParametricCoulombNeumann.constraint hr a ha (ambientJoint G hr q)) hc
  convert hp using 1
  funext v
  exact constraint_eq_project G hr a ha haLie v

@[simp] theorem constraint_zero (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie) :
    constraint G hr a ha haLie 0 = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  change ParametricCoulombNeumann.raw hr a (ambientJoint G hr 0) = 0
  simp only [map_zero,ParametricCoulombNeumann.raw,ParametricCoulombData.coefficientTerm,
    ParametricCoulombData.coefficientEntry,ParametricCoulombData.sourceTerm,map_zero,
    zero_apply,add_zero,Finset.sum_const_zero,
    NonlinearCoulombMap.constraint_zero]

theorem full_weak (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (q : Joint G hr) (w : SobolevTraceLinear.Space rank (0 : Domain) r) :
    inner ℝ (ParametricCoulombNeumann.gaugeFlux hr a (ambientJoint G hr q))
      (SobolevTraceLinear.graphGradient w) =
    -inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r))
      (constraint G hr a ha haLie q).val.val) (SobolevTraceLinear.graphValue w) :=
  ParametricCoulombNeumann.full_weak hr a ha (ambientJoint G hr q) w


theorem strict_derivative_zero (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie) :
    HasStrictFDerivAt (constraint G hr a ha haLie)
      ((NeumannPerturbationGraph.lieSource G hr).coprod
        (LieNeumannCoulombMap.linearization G hr a)) 0 := by
  have hc := (ParametricCoulombDerivative.strict_derivative_zero hr a ha).comp
    (0 : Joint G hr) (ambientJoint G hr).hasStrictFDerivAt
  have hp := (sourceProjection (r := r) G).hasStrictFDerivAt.comp (0 : Joint G hr) hc
  have hL : (NeumannPerturbationGraph.lieSource G hr).coprod
      (LieNeumannCoulombMap.linearization G hr a) =
      (sourceProjection G).comp ((ParametricCoulombDerivative.linearization hr a).comp (ambientJoint G hr)) := by
    apply ContinuousLinearMap.ext
    rintro ⟨p,u⟩
    change NeumannPerturbationGraph.lieSource G hr p + LieNeumannCoulombMap.linearization G hr a u =
      sourceProjection G (NeumannPerturbationGraph.compatibleSource hr p.val +
        NonlinearCoulombNeumann.linearization hr a u.val)
    have hs : NeumannPerturbationGraph.lieSource G hr p =
        sourceProjection G (NeumannPerturbationGraph.compatibleSource hr p.val) := by
      apply Subtype.ext
      exact (sourceProjection_eq_self G _ (NeumannPerturbationGraph.lieSource G hr p).property).symm
    exact (congrArg₂ (· + ·) hs rfl).trans
      ((sourceProjection G).map_add (NeumannPerturbationGraph.compatibleSource hr p.val)
        (NonlinearCoulombNeumann.linearization hr a u.val)).symm
  convert hp using 1
  · funext q
    exact constraint_eq_project G hr a ha haLie q

end
end YangMillsUniqueness.Spatial.LieParametricCoulombMap
