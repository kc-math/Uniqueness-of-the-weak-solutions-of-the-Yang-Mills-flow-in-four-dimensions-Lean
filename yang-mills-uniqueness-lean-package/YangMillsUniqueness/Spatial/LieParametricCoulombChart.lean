import YangMillsUniqueness.Spatial.LieParametricCoulombMap
import YangMillsUniqueness.Spatial.LieCoulombLocalChart
import YangMillsUniqueness.Spatial.ParametricBlockEquivalence
import YangMillsUniqueness.Spatial.ParametricChartBranch

/-!
# Actual parameter-dependent Coulomb chart on the boundary-compatible graph

The genuine joint map has an explicitly invertible triangular strict
derivative. The actual inverse function theorem constructs a continuous
Lie-valued Neumann gauge parameter solving the actual joint constraint
for every sufficiently small parameter in the full-H1 boundary-compatible
perturbation graph. This parameter space is part of the statement.
-/

namespace YangMillsUniqueness.Spatial.LieParametricCoulombChart
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment LieNeumannSpaces
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (G : ClosedMatrixGroup rank) (hr : 0 < r)

instance lieParameter_normedSpace : NormedSpace ℝ (NeumannPerturbationGraph.LieSpace G hr) :=
  Submodule.normedSpace (NeumannPerturbationGraph.lieGraph G hr)

variable (a : NonlinearCoulombData.Coefficient rank 0 r)
variable (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
variable (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)

def totalMap (z : LieParametricCoulombMap.Joint G hr) :
    NeumannPerturbationGraph.LieSpace G hr × LieY G r :=
  (z.1,LieParametricCoulombMap.constraint G hr a ha haLie z)

variable (hs3 : ThirdNeumannCriticalInverseThree.size hr a < 1)
variable (hs2 : BallCriticalNeumannInverse.size rank a < 1)

def blockEquivalence : (LieParametricCoulombMap.Joint G hr) ≃L[ℝ]
    (NeumannPerturbationGraph.LieSpace G hr × LieY G r) :=
  ParametricBlockEquivalence.block
    (P := NeumannPerturbationGraph.LieSpace G hr) (X := LieX G hr) (Y := LieY G r)
    (NeumannPerturbationGraph.lieSource G hr)
    (LieCoulombLocalChart.derivativeEquivalence G hr a ha haLie hs3 hs2)

theorem strict_derivative_zero :
    HasStrictFDerivAt (totalMap G hr a ha haLie)
      (blockEquivalence G hr a ha haLie hs3 hs2 :
        LieParametricCoulombMap.Joint G hr →L[ℝ] (NeumannPerturbationGraph.LieSpace G hr × LieY G r)) (0,0) := by
  have hΦ : HasStrictFDerivAt (LieParametricCoulombMap.constraint G hr a ha haLie)
      ((NeumannPerturbationGraph.lieSource G hr).coprod (LieNeumannCoulombMap.linearization G hr a))
      (0 : LieParametricCoulombMap.Joint G hr) :=
    LieParametricCoulombMap.strict_derivative_zero G hr a ha haLie
  have hfst : HasStrictFDerivAt (fun q : LieParametricCoulombMap.Joint G hr => q.1)
      (ContinuousLinearMap.fst ℝ (NeumannPerturbationGraph.LieSpace G hr) (LieX G hr))
      (0 : LieParametricCoulombMap.Joint G hr) := by
    convert ((ContinuousLinearMap.fst ℝ (NeumannPerturbationGraph.LieSpace G hr) (LieX G hr)).hasStrictFDerivAt
      (x := (0 : LieParametricCoulombMap.Joint G hr))) using 1
    funext q
    rfl
  have ht := HasStrictFDerivAt.prodMk (𝕜 := ℝ)
    (E := LieParametricCoulombMap.Joint G hr)
    (F := NeumannPerturbationGraph.LieSpace G hr) (G := LieY G r) hfst hΦ
  have hb := ParametricBlockEquivalence.block_coe
    (P := NeumannPerturbationGraph.LieSpace G hr) (X := LieX G hr) (Y := LieY G r)
    (NeumannPerturbationGraph.lieSource G hr)
    (LieCoulombLocalChart.derivativeEquivalence G hr a ha haLie hs3 hs2)
  have he := congrArg (fun L : LieX G hr →L[ℝ] LieY G r =>
    (ContinuousLinearMap.fst ℝ (NeumannPerturbationGraph.LieSpace G hr) (LieX G hr)).prod
      ((NeumannPerturbationGraph.lieSource G hr).coprod L))
    (LieCoulombLocalChart.derivativeEquivalence_coe G hr a ha haLie hs3 hs2)
  exact ht.congr_fderiv (hb.trans he).symm

def chart : OpenPartialHomeomorph (LieParametricCoulombMap.Joint G hr)
    (NeumannPerturbationGraph.LieSpace G hr × LieY G r) :=
  (strict_derivative_zero G hr a ha haLie hs3 hs2).toOpenPartialHomeomorph (totalMap G hr a ha haLie)

theorem chart_apply (z : LieParametricCoulombMap.Joint G hr) :
    chart G hr a ha haLie hs3 hs2 z =
      (z.1,LieParametricCoulombMap.constraint G hr a ha haLie z) := rfl

theorem zero_source : (0,0) ∈ (chart G hr a ha haLie hs3 hs2).source :=
  (strict_derivative_zero G hr a ha haLie hs3 hs2).mem_toOpenPartialHomeomorph_source

theorem zero_target : (0,0) ∈ (chart G hr a ha haLie hs3 hs2).target := by
  exact ParametricChartBranch.zero_target (chart G hr a ha haLie hs3 hs2)
    (LieParametricCoulombMap.constraint G hr a ha haLie)
    (chart_apply G hr a ha haLie hs3 hs2) (zero_source G hr a ha haLie hs3 hs2)
    (LieParametricCoulombMap.constraint_zero G hr a ha haLie)

def parameterSet : Set (NeumannPerturbationGraph.LieSpace G hr) :=
  ParametricChartBranch.parameterSet (chart G hr a ha haLie hs3 hs2)

def solution : NeumannPerturbationGraph.LieSpace G hr → LieX G hr :=
  ParametricChartBranch.branch (chart G hr a ha haLie hs3 hs2)

theorem parameterSet_open : IsOpen (parameterSet G hr a ha haLie hs3 hs2) :=
  ParametricChartBranch.parameterSet_open _

theorem zero_parameterSet : (0 : NeumannPerturbationGraph.LieSpace G hr) ∈ parameterSet G hr a ha haLie hs3 hs2 :=
  zero_target G hr a ha haLie hs3 hs2

theorem solution_continuousOn :
    ContinuousOn (solution G hr a ha haLie hs3 hs2) (parameterSet G hr a ha haLie hs3 hs2) :=
  ParametricChartBranch.branch_continuousOn _

theorem solution_zero : solution G hr a ha haLie hs3 hs2 0 = 0 :=
  ParametricChartBranch.branch_zero _ _ (chart_apply G hr a ha haLie hs3 hs2)
    (zero_source G hr a ha haLie hs3 hs2) (LieParametricCoulombMap.constraint_zero G hr a ha haLie)

theorem solution_mem_source {p : NeumannPerturbationGraph.LieSpace G hr}
    (hp : p ∈ parameterSet G hr a ha haLie hs3 hs2) :
    (p,solution G hr a ha haLie hs3 hs2 p) ∈ (chart G hr a ha haLie hs3 hs2).source :=
  ParametricChartBranch.branch_mem_source _ _ (chart_apply G hr a ha haLie hs3 hs2) hp

theorem solution_equation {p : NeumannPerturbationGraph.LieSpace G hr}
    (hp : p ∈ parameterSet G hr a ha haLie hs3 hs2) :
    LieParametricCoulombMap.constraint G hr a ha haLie (p,solution G hr a ha haLie hs3 hs2 p)=0 :=
  ParametricChartBranch.branch_equation _ _ (chart_apply G hr a ha haLie hs3 hs2) hp

/-- The chosen actual gauge has zero pairing against every full weak H1
potential test, including tests with nonzero boundary value. -/
theorem solution_full_weak {p : NeumannPerturbationGraph.LieSpace G hr}
    (hp : p ∈ parameterSet G hr a ha haLie hs3 hs2)
    (w : SobolevTraceLinear.Space rank (0 : Domain) r) :
    inner ℝ (ParametricCoulombNeumann.gaugeFlux hr a
      (LieParametricCoulombMap.ambientJoint G hr
        (p,solution G hr a ha haLie hs3 hs2 p)))
      (SobolevTraceLinear.graphGradient w) = 0 := by
  have h := LieParametricCoulombMap.full_weak G hr a ha haLie
    (p,solution G hr a ha haLie hs3 hs2 p) w
  have hz : (LieParametricCoulombMap.constraint G hr a ha haLie
      (p,solution G hr a ha haLie hs3 hs2 p)).val.val = 0 :=
    congrArg (fun f : LieY G r => f.val.val) (solution_equation G hr a ha haLie hs3 hs2 hp)
  have he := congrArg (fun f : ThirdNeumannOperator.ForcingValue rank r =>
    -inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) f)
      (SobolevTraceLinear.graphValue w)) hz
  exact h.trans (he.trans (by simp only [map_zero,inner_zero_left,neg_zero]))

theorem solution_unique {p : NeumannPerturbationGraph.LieSpace G hr} {u : LieX G hr}
    (hu : (p,u) ∈ (chart G hr a ha haLie hs3 hs2).source)
    (hΦ : LieParametricCoulombMap.constraint G hr a ha haLie (p,u)=0) :
    u=solution G hr a ha haLie hs3 hs2 p :=
  ParametricChartBranch.branch_unique _ _ (chart_apply G hr a ha haLie hs3 hs2) hu hΦ

theorem unique_solution {p : NeumannPerturbationGraph.LieSpace G hr}
    (hp : p ∈ parameterSet G hr a ha haLie hs3 hs2) :
    ∃! u : LieX G hr, (p,u) ∈ (chart G hr a ha haLie hs3 hs2).source ∧
      LieParametricCoulombMap.constraint G hr a ha haLie (p,u)=0 :=
  ParametricChartBranch.unique_solution _ _ (chart_apply G hr a ha haLie hs3 hs2) hp

include hs3 hs2

/-- Actual local solvability on the full-H1 boundary-compatible perturbation graph. -/
theorem exists_neighborhood_solution :
    ∃ Ω : Set (LieParametricCoulombMap.Joint G hr),
      ∃ V : Set (NeumannPerturbationGraph.LieSpace G hr),
      ∃ u : NeumannPerturbationGraph.LieSpace G hr → LieX G hr,
      IsOpen Ω ∧ (0,0) ∈ Ω ∧ IsOpen V ∧ 0 ∈ V ∧ ContinuousOn u V ∧ u 0=0 ∧
      ∀ p ∈ V, (p,u p) ∈ Ω ∧ LieParametricCoulombMap.constraint G hr a ha haLie (p,u p)=0 ∧
        ∀ v : LieX G hr, (p,v) ∈ Ω → LieParametricCoulombMap.constraint G hr a ha haLie (p,v)=0 → v=u p := by
  refine ⟨(chart G hr a ha haLie hs3 hs2).source,parameterSet G hr a ha haLie hs3 hs2,
    solution G hr a ha haLie hs3 hs2,(chart G hr a ha haLie hs3 hs2).open_source,
    zero_source G hr a ha haLie hs3 hs2,parameterSet_open G hr a ha haLie hs3 hs2,
    zero_parameterSet G hr a ha haLie hs3 hs2,solution_continuousOn G hr a ha haLie hs3 hs2,
    solution_zero G hr a ha haLie hs3 hs2,?_⟩
  intro p hp
  exact ⟨solution_mem_source G hr a ha haLie hs3 hs2 hp,solution_equation G hr a ha haLie hs3 hs2 hp,
    fun v hv hΦ => solution_unique G hr a ha haLie hs3 hs2 hv hΦ⟩

end
end YangMillsUniqueness.Spatial.LieParametricCoulombChart
