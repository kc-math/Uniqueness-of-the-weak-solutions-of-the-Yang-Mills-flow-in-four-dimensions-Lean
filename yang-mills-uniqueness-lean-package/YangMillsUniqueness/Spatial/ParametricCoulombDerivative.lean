import YangMillsUniqueness.Spatial.ParametricCoulombNeumann
import YangMillsUniqueness.Spatial.ParametricCoulombDifferential

/-!
# The genuine joint differential at the zero perturbation

The mixed connection term has zero differential and the weighted source
has its literal original source differential. The compatible target
restriction preserves the same derivative.
-/

namespace YangMillsUniqueness.Spatial.ParametricCoulombDerivative
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdNeumannOperator ParametricCoulombNeumann
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (hr : 0 < r)

def rawLinearization (a : NonlinearCoulombData.Coefficient rank 0 r) :
    Joint rank hr →L[ℝ] ForcingValue rank r :=
  source (rank := rank) hr + (NonlinearCoulombDerivative.linearization 0 hr a).comp (potential (rank := rank) hr)

theorem raw_strict_derivative_zero (a : NonlinearCoulombData.Coefficient rank 0 r) :
    HasStrictFDerivAt (raw hr a) (rawLinearization hr a) 0 := by
  have hb := (NonlinearCoulombDerivative.strict_derivative_zero 0 hr a).comp
    (0 : Joint rank hr) (potential (rank := rank) hr).hasStrictFDerivAt
  have hc := ParametricCoulombDifferential.coefficientTerm_strict_zero 0 hr
    (coefficient (rank := rank) hr) (potential (rank := rank) hr)
  have hg := ParametricCoulombDifferential.sourceTerm_strict_zero 0 hr
    (source (rank := rank) hr) (potential (rank := rank) hr)
  have h := (hb.add hc).add hg
  convert h using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro q
    change source (rank := rank) hr q + NonlinearCoulombDerivative.linearization 0 hr a (potential (rank := rank) hr q) =
      (NonlinearCoulombDerivative.linearization 0 hr a (potential (rank := rank) hr q)+0)+source (rank := rank) hr q
    abel

def linearization (a : NonlinearCoulombData.Coefficient rank 0 r) :
    Joint rank hr →L[ℝ] Forcing rank r :=
  (NeumannPerturbationGraph.compatibleSource hr).coprod (NonlinearCoulombNeumann.linearization hr a)

theorem linearization_eq_project (a : NonlinearCoulombData.Coefficient rank 0 r) :
    linearization hr a = (NonlinearCoulombNeumann.project hr).comp (rawLinearization hr a) := by
  apply ContinuousLinearMap.ext
  intro q
  apply Subtype.ext
  change NeumannPerturbationGraph.source (rank := rank) hr q.1 +
    NonlinearCoulombNeumann.center (NonlinearCoulombDerivative.linearization 0 hr a q.2.val) =
    NonlinearCoulombNeumann.center (NeumannPerturbationGraph.source (rank := rank) hr q.1 +
      NonlinearCoulombDerivative.linearization 0 hr a q.2.val)
  rw [map_add,NonlinearCoulombNeumann.center_eq_self _
    (NeumannPerturbationGraph.source_integralL_zero hr q.1)]

theorem strict_derivative_zero (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) :
    HasStrictFDerivAt (constraint hr a ha) (linearization hr a) 0 := by
  have hp := (NonlinearCoulombNeumann.project (rank := rank) hr).hasStrictFDerivAt.comp
    (0 : Joint rank hr) (raw_strict_derivative_zero hr a)
  rw [linearization_eq_project]
  convert hp using 1
  funext q
  exact constraint_eq_project hr a ha q

end
end YangMillsUniqueness.Spatial.ParametricCoulombDerivative
