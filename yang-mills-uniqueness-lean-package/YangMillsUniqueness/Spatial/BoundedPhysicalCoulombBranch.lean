import YangMillsUniqueness.Spatial.LieParametricCoulombChart
import YangMillsUniqueness.Spatial.BoundedGaugeConjugationLie

/-!
# Actual Coulomb branch for bounded zero-normal physical perturbations

A fixed bounded W1,4 group-valued gauge gives an actual continuous linear
conjugation from the bounded physical Neumann graph into the Lie-valued
L4/L3 perturbation graph. Its actual preimage of the proved chart
neighborhood carries a continuous, locally unique Coulomb gauge branch.
The physical perturbations retain the full H1 zero-normal condition.
-/

namespace YangMillsUniqueness.Spatial.BoundedPhysicalCoulombBranch
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment LieNeumannSpaces
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (G : ClosedMatrixGroup rank) (hr : 0 < r)
variable (a : NonlinearCoulombData.Coefficient rank 0 r)
variable (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
variable (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
variable (hs3 : ThirdNeumannCriticalInverseThree.size hr a < 1)
variable (hs2 : BallCriticalNeumannInverse.size rank a < 1)
variable (S : BoundedGaugeConjugationData.Field rank r)
variable (hS : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), S.value x ∈ G.carrier)

def jointMap (z : BoundedNeumannPerturbationGraph.LieSpace G hr × LieX G hr) :
    LieParametricCoulombMap.Joint G hr :=
  (BoundedGaugeConjugationLie.conjugation G hr S hS z.1,z.2)

theorem jointMap_continuous : Continuous (jointMap G hr S hS) :=
  ((BoundedGaugeConjugationLie.conjugation G hr S hS).continuous.comp continuous_fst).prodMk continuous_snd

def sourceSet : Set (BoundedNeumannPerturbationGraph.LieSpace G hr × LieX G hr) :=
  (jointMap G hr S hS) ⁻¹' (LieParametricCoulombChart.chart G hr a ha haLie hs3 hs2).source

def parameterSet : Set (BoundedNeumannPerturbationGraph.LieSpace G hr) :=
  (BoundedGaugeConjugationLie.conjugation G hr S hS) ⁻¹'
    LieParametricCoulombChart.parameterSet G hr a ha haLie hs3 hs2

def solution (p : BoundedNeumannPerturbationGraph.LieSpace G hr) : LieX G hr :=
  LieParametricCoulombChart.solution G hr a ha haLie hs3 hs2
    (BoundedGaugeConjugationLie.conjugation G hr S hS p)

theorem sourceSet_open : IsOpen (sourceSet G hr a ha haLie hs3 hs2 S hS) :=
  (LieParametricCoulombChart.chart G hr a ha haLie hs3 hs2).open_source.preimage
    (jointMap_continuous G hr S hS)

theorem parameterSet_open : IsOpen (parameterSet G hr a ha haLie hs3 hs2 S hS) :=
  (LieParametricCoulombChart.parameterSet_open G hr a ha haLie hs3 hs2).preimage
    (BoundedGaugeConjugationLie.conjugation G hr S hS).continuous

theorem zero_sourceSet : (0,0) ∈ sourceSet G hr a ha haLie hs3 hs2 S hS := by
  change ((BoundedGaugeConjugationLie.conjugation G hr S hS) 0,0) ∈
    (LieParametricCoulombChart.chart G hr a ha haLie hs3 hs2).source
  simpa only [map_zero] using LieParametricCoulombChart.zero_source G hr a ha haLie hs3 hs2

theorem zero_parameterSet : (0 : BoundedNeumannPerturbationGraph.LieSpace G hr) ∈
    parameterSet G hr a ha haLie hs3 hs2 S hS := by
  change (BoundedGaugeConjugationLie.conjugation G hr S hS) 0 ∈
    LieParametricCoulombChart.parameterSet G hr a ha haLie hs3 hs2
  simpa only [map_zero] using LieParametricCoulombChart.zero_parameterSet G hr a ha haLie hs3 hs2

theorem solution_continuousOn :
    ContinuousOn (solution G hr a ha haLie hs3 hs2 S hS)
      (parameterSet G hr a ha haLie hs3 hs2 S hS) :=
  (LieParametricCoulombChart.solution_continuousOn G hr a ha haLie hs3 hs2).comp
    (BoundedGaugeConjugationLie.conjugation G hr S hS).continuous.continuousOn
    (fun _ hp => hp)

theorem solution_zero : solution G hr a ha haLie hs3 hs2 S hS 0 = 0 :=
  (congrArg (LieParametricCoulombChart.solution G hr a ha haLie hs3 hs2)
    (map_zero (BoundedGaugeConjugationLie.conjugation G hr S hS))).trans
      (LieParametricCoulombChart.solution_zero G hr a ha haLie hs3 hs2)

theorem solution_mem_source {p : BoundedNeumannPerturbationGraph.LieSpace G hr}
    (hp : p ∈ parameterSet G hr a ha haLie hs3 hs2 S hS) :
    (p,solution G hr a ha haLie hs3 hs2 S hS p) ∈ sourceSet G hr a ha haLie hs3 hs2 S hS :=
  LieParametricCoulombChart.solution_mem_source G hr a ha haLie hs3 hs2 hp

theorem solution_equation {p : BoundedNeumannPerturbationGraph.LieSpace G hr}
    (hp : p ∈ parameterSet G hr a ha haLie hs3 hs2 S hS) :
    LieParametricCoulombMap.constraint G hr a ha haLie
      (BoundedGaugeConjugationLie.conjugation G hr S hS p,
        solution G hr a ha haLie hs3 hs2 S hS p) = 0 :=
  LieParametricCoulombChart.solution_equation G hr a ha haLie hs3 hs2 hp

theorem solution_full_weak {p : BoundedNeumannPerturbationGraph.LieSpace G hr}
    (hp : p ∈ parameterSet G hr a ha haLie hs3 hs2 S hS)
    (w : SobolevTraceLinear.Space rank (0 : Domain) r) :
    inner ℝ (ParametricCoulombNeumann.gaugeFlux hr a
      (LieParametricCoulombMap.ambientJoint G hr
        (BoundedGaugeConjugationLie.conjugation G hr S hS p,
          solution G hr a ha haLie hs3 hs2 S hS p)))
      (SobolevTraceLinear.graphGradient w) = 0 :=
  LieParametricCoulombChart.solution_full_weak G hr a ha haLie hs3 hs2 hp w

theorem solution_unique {p : BoundedNeumannPerturbationGraph.LieSpace G hr} {u : LieX G hr}
    (hu : (p,u) ∈ sourceSet G hr a ha haLie hs3 hs2 S hS)
    (hΦ : LieParametricCoulombMap.constraint G hr a ha haLie
      (BoundedGaugeConjugationLie.conjugation G hr S hS p,u) = 0) :
    u = solution G hr a ha haLie hs3 hs2 S hS p :=
  LieParametricCoulombChart.solution_unique G hr a ha haLie hs3 hs2 hu hΦ

theorem unique_solution {p : BoundedNeumannPerturbationGraph.LieSpace G hr}
    (hp : p ∈ parameterSet G hr a ha haLie hs3 hs2 S hS) :
    ∃! u : LieX G hr, (p,u) ∈ sourceSet G hr a ha haLie hs3 hs2 S hS ∧
      LieParametricCoulombMap.constraint G hr a ha haLie
        (BoundedGaugeConjugationLie.conjugation G hr S hS p,u) = 0 := by
  refine ⟨solution G hr a ha haLie hs3 hs2 S hS p,
    ⟨solution_mem_source G hr a ha haLie hs3 hs2 S hS hp,
      solution_equation G hr a ha haLie hs3 hs2 S hS hp⟩,?_⟩
  intro u hu
  exact solution_unique G hr a ha haLie hs3 hs2 S hS hu.1 hu.2

include hs3 hs2

/-- Actual local physical solvability in the bounded full-H1 zero-normal graph. -/
theorem exists_neighborhood_solution :
    ∃ Ω : Set (BoundedNeumannPerturbationGraph.LieSpace G hr × LieX G hr),
      ∃ V : Set (BoundedNeumannPerturbationGraph.LieSpace G hr),
      ∃ u : BoundedNeumannPerturbationGraph.LieSpace G hr → LieX G hr,
      IsOpen Ω ∧ (0,0) ∈ Ω ∧ IsOpen V ∧ 0 ∈ V ∧ ContinuousOn u V ∧ u 0 = 0 ∧
      ∀ p ∈ V, (p,u p) ∈ Ω ∧
        LieParametricCoulombMap.constraint G hr a ha haLie
          (BoundedGaugeConjugationLie.conjugation G hr S hS p,u p) = 0 ∧
        (∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
          inner ℝ (ParametricCoulombNeumann.gaugeFlux hr a
            (LieParametricCoulombMap.ambientJoint G hr
              (BoundedGaugeConjugationLie.conjugation G hr S hS p,u p)))
            (SobolevTraceLinear.graphGradient w) = 0) ∧
        ∀ v : LieX G hr, (p,v) ∈ Ω →
          LieParametricCoulombMap.constraint G hr a ha haLie
            (BoundedGaugeConjugationLie.conjugation G hr S hS p,v) = 0 → v = u p := by
  refine ⟨sourceSet G hr a ha haLie hs3 hs2 S hS,
    parameterSet G hr a ha haLie hs3 hs2 S hS,solution G hr a ha haLie hs3 hs2 S hS,
    sourceSet_open G hr a ha haLie hs3 hs2 S hS,zero_sourceSet G hr a ha haLie hs3 hs2 S hS,
    parameterSet_open G hr a ha haLie hs3 hs2 S hS,zero_parameterSet G hr a ha haLie hs3 hs2 S hS,
    solution_continuousOn G hr a ha haLie hs3 hs2 S hS,solution_zero G hr a ha haLie hs3 hs2 S hS,?_⟩
  intro p hp
  exact ⟨solution_mem_source G hr a ha haLie hs3 hs2 S hS hp,
    solution_equation G hr a ha haLie hs3 hs2 S hS hp,
    solution_full_weak G hr a ha haLie hs3 hs2 S hS hp,
    fun v hv hΦ => solution_unique G hr a ha haLie hs3 hs2 S hS hv hΦ⟩

end
end YangMillsUniqueness.Spatial.BoundedPhysicalCoulombBranch
