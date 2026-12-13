import YangMillsUniqueness.Spatial.PreparedNeumannPath
import YangMillsUniqueness.Spatial.BoundedPhysicalCoulombBranch

/-!
# Actual local Coulomb branch along explicitly prepared physical families

The explicit boundary preparation sends every jointly smooth Lie-valued
physical family to actual bounded zero-normal graph data. Differences
from a base parameter enter the proved physical Coulomb branch
continuously. The actual preimage neighborhoods give a continuous
Lie-valued Neumann parameter, zero at the base parameter, solving the
literal constraint and its full H1 weak formulation.

The fixed bounded gauge and the already Coulomb coefficient remain
explicit inputs. The solved varying coefficient is the base coefficient
plus the conjugate of the actual prepared difference. A full composed
physical gauge and quantitative admissibility margins are separate
statements.
-/

namespace YangMillsUniqueness.Spatial.PreparedPhysicalCoulombBranch
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment LieNeumannSpaces
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (G : ClosedMatrixGroup rank) (hr : 0 < r)
variable (a : NonlinearCoulombData.Coefficient rank 0 r)
variable (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
variable (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
variable (hs3 : ThirdNeumannCriticalInverseThree.size hr a < 1)
variable (hs2 : BallCriticalNeumannInverse.size rank a < 1)
variable (S : BoundedGaugeConjugationData.Field rank r)
variable (hS : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), S.value x ∈ G.carrier)
variable (A : P → MatrixConnection rank)
variable (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × EuclideanFour => A z.1 z.2 i))
variable (hLie : ∀ t x i, A t x i ∈ G.lie) (t₀ : P)

def jointMap (z : P × LieX G hr) :
    BoundedNeumannPerturbationGraph.LieSpace G hr × LieX G hr :=
  (PreparedNeumannPath.variation G hr A hA hLie t₀ z.1,z.2)

theorem jointMap_continuous : Continuous (jointMap G hr A hA hLie t₀) :=
  ((PreparedNeumannPath.continuous_variation G hr A hA hLie t₀).comp continuous_fst).prodMk continuous_snd

def sourceSet : Set (P × LieX G hr) :=
  (jointMap G hr A hA hLie t₀) ⁻¹'
    BoundedPhysicalCoulombBranch.sourceSet G hr a ha haLie hs3 hs2 S hS

def parameterSet : Set P :=
  (PreparedNeumannPath.variation G hr A hA hLie t₀) ⁻¹'
    BoundedPhysicalCoulombBranch.parameterSet G hr a ha haLie hs3 hs2 S hS

def solution (t : P) : LieX G hr :=
  BoundedPhysicalCoulombBranch.solution G hr a ha haLie hs3 hs2 S hS
    (PreparedNeumannPath.variation G hr A hA hLie t₀ t)

theorem sourceSet_open : IsOpen (sourceSet G hr a ha haLie hs3 hs2 S hS A hA hLie t₀) :=
  (BoundedPhysicalCoulombBranch.sourceSet_open G hr a ha haLie hs3 hs2 S hS).preimage
    (jointMap_continuous G hr A hA hLie t₀)

theorem parameterSet_open : IsOpen (parameterSet G hr a ha haLie hs3 hs2 S hS A hA hLie t₀) :=
  (BoundedPhysicalCoulombBranch.parameterSet_open G hr a ha haLie hs3 hs2 S hS).preimage
    (PreparedNeumannPath.continuous_variation G hr A hA hLie t₀)

theorem base_sourceSet : (t₀,0) ∈ sourceSet G hr a ha haLie hs3 hs2 S hS A hA hLie t₀ := by
  change (PreparedNeumannPath.variation G hr A hA hLie t₀ t₀,0) ∈
    BoundedPhysicalCoulombBranch.sourceSet G hr a ha haLie hs3 hs2 S hS
  simpa only [PreparedNeumannPath.variation_self] using
    BoundedPhysicalCoulombBranch.zero_sourceSet G hr a ha haLie hs3 hs2 S hS

theorem base_parameterSet : t₀ ∈ parameterSet G hr a ha haLie hs3 hs2 S hS A hA hLie t₀ := by
  change PreparedNeumannPath.variation G hr A hA hLie t₀ t₀ ∈
    BoundedPhysicalCoulombBranch.parameterSet G hr a ha haLie hs3 hs2 S hS
  simpa only [PreparedNeumannPath.variation_self] using
    BoundedPhysicalCoulombBranch.zero_parameterSet G hr a ha haLie hs3 hs2 S hS

theorem solution_continuousOn :
    ContinuousOn (solution G hr a ha haLie hs3 hs2 S hS A hA hLie t₀)
      (parameterSet G hr a ha haLie hs3 hs2 S hS A hA hLie t₀) :=
  (BoundedPhysicalCoulombBranch.solution_continuousOn G hr a ha haLie hs3 hs2 S hS).comp
    (PreparedNeumannPath.continuous_variation G hr A hA hLie t₀).continuousOn
    (fun _ ht => ht)

theorem solution_base : solution G hr a ha haLie hs3 hs2 S hS A hA hLie t₀ t₀ = 0 :=
  (congrArg (BoundedPhysicalCoulombBranch.solution G hr a ha haLie hs3 hs2 S hS)
    (PreparedNeumannPath.variation_self G hr A hA hLie t₀)).trans
      (BoundedPhysicalCoulombBranch.solution_zero G hr a ha haLie hs3 hs2 S hS)

theorem solution_mem_source {t : P}
    (ht : t ∈ parameterSet G hr a ha haLie hs3 hs2 S hS A hA hLie t₀) :
    (t,solution G hr a ha haLie hs3 hs2 S hS A hA hLie t₀ t) ∈
      sourceSet G hr a ha haLie hs3 hs2 S hS A hA hLie t₀ :=
  BoundedPhysicalCoulombBranch.solution_mem_source G hr a ha haLie hs3 hs2 S hS ht

theorem solution_equation {t : P}
    (ht : t ∈ parameterSet G hr a ha haLie hs3 hs2 S hS A hA hLie t₀) :
    LieParametricCoulombMap.constraint G hr a ha haLie
      (BoundedGaugeConjugationLie.conjugation G hr S hS
        (PreparedNeumannPath.variation G hr A hA hLie t₀ t),
        solution G hr a ha haLie hs3 hs2 S hS A hA hLie t₀ t) = 0 :=
  BoundedPhysicalCoulombBranch.solution_equation G hr a ha haLie hs3 hs2 S hS ht

theorem solution_full_weak {t : P}
    (ht : t ∈ parameterSet G hr a ha haLie hs3 hs2 S hS A hA hLie t₀)
    (w : SobolevTraceLinear.Space rank (0 : Domain) r) :
    inner ℝ (ParametricCoulombNeumann.gaugeFlux hr a
      (LieParametricCoulombMap.ambientJoint G hr
        (BoundedGaugeConjugationLie.conjugation G hr S hS
          (PreparedNeumannPath.variation G hr A hA hLie t₀ t),
          solution G hr a ha haLie hs3 hs2 S hS A hA hLie t₀ t)))
      (SobolevTraceLinear.graphGradient w) = 0 :=
  BoundedPhysicalCoulombBranch.solution_full_weak G hr a ha haLie hs3 hs2 S hS ht w

theorem solution_unique {t : P} {u : LieX G hr}
    (hu : (t,u) ∈ sourceSet G hr a ha haLie hs3 hs2 S hS A hA hLie t₀)
    (hΦ : LieParametricCoulombMap.constraint G hr a ha haLie
      (BoundedGaugeConjugationLie.conjugation G hr S hS
        (PreparedNeumannPath.variation G hr A hA hLie t₀ t),u) = 0) :
    u = solution G hr a ha haLie hs3 hs2 S hS A hA hLie t₀ t :=
  BoundedPhysicalCoulombBranch.solution_unique G hr a ha haLie hs3 hs2 S hS hu hΦ

include hs3 hs2

/-- Actual local branch along a jointly smooth Lie-valued family after explicit
boundary preparation, with uniqueness in the actual pulled-back neighborhood. -/
theorem exists_neighborhood_solution :
    ∃ Ω : Set (P × LieX G hr), ∃ V : Set P, ∃ u : P → LieX G hr,
      IsOpen Ω ∧ (t₀,0) ∈ Ω ∧ IsOpen V ∧ t₀ ∈ V ∧ ContinuousOn u V ∧ u t₀ = 0 ∧
      ∀ t ∈ V, (t,u t) ∈ Ω ∧
        LieParametricCoulombMap.constraint G hr a ha haLie
          (BoundedGaugeConjugationLie.conjugation G hr S hS
            (PreparedNeumannPath.variation G hr A hA hLie t₀ t),u t) = 0 ∧
        (∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
          inner ℝ (ParametricCoulombNeumann.gaugeFlux hr a
            (LieParametricCoulombMap.ambientJoint G hr
              (BoundedGaugeConjugationLie.conjugation G hr S hS
                (PreparedNeumannPath.variation G hr A hA hLie t₀ t),u t)))
            (SobolevTraceLinear.graphGradient w) = 0) ∧
        ∀ v : LieX G hr, (t,v) ∈ Ω →
          LieParametricCoulombMap.constraint G hr a ha haLie
            (BoundedGaugeConjugationLie.conjugation G hr S hS
              (PreparedNeumannPath.variation G hr A hA hLie t₀ t),v) = 0 → v = u t := by
  refine ⟨sourceSet G hr a ha haLie hs3 hs2 S hS A hA hLie t₀,
    parameterSet G hr a ha haLie hs3 hs2 S hS A hA hLie t₀,
    solution G hr a ha haLie hs3 hs2 S hS A hA hLie t₀,
    sourceSet_open G hr a ha haLie hs3 hs2 S hS A hA hLie t₀,
    base_sourceSet G hr a ha haLie hs3 hs2 S hS A hA hLie t₀,
    parameterSet_open G hr a ha haLie hs3 hs2 S hS A hA hLie t₀,
    base_parameterSet G hr a ha haLie hs3 hs2 S hS A hA hLie t₀,
    solution_continuousOn G hr a ha haLie hs3 hs2 S hS A hA hLie t₀,
    solution_base G hr a ha haLie hs3 hs2 S hS A hA hLie t₀,?_⟩
  intro t ht
  exact ⟨solution_mem_source G hr a ha haLie hs3 hs2 S hS A hA hLie t₀ ht,
    solution_equation G hr a ha haLie hs3 hs2 S hS A hA hLie t₀ ht,
    solution_full_weak G hr a ha haLie hs3 hs2 S hS A hA hLie t₀ ht,
    fun v hv hΦ => solution_unique G hr a ha haLie hs3 hs2 S hS A hA hLie t₀ hv hΦ⟩

end
end YangMillsUniqueness.Spatial.PreparedPhysicalCoulombBranch
