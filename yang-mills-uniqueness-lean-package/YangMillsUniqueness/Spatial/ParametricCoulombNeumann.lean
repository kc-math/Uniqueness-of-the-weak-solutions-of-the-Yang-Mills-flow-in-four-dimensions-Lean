import YangMillsUniqueness.Spatial.ParametricCoulombConnection
import YangMillsUniqueness.Spatial.NeumannPerturbationGraph
import YangMillsUniqueness.Spatial.ThirdSobolevNormalAlgebra

/-!
# Actual joint Coulomb map for a normal divergence graph

The varying connection is a genuine L4 class with a genuine L3 weak
divergence and zero full weak normal flux. The weighted Green identity
proves compatibility of the literal nonlinear divergence. A bounded mean
projection then supplies analytic structure without altering any value.
-/

namespace YangMillsUniqueness.Spatial.ParametricCoulombNeumann
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdNeumannOperator NonlinearCoulombData
open ParametricCoulombData
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (hr : 0 < r)

abbrev Joint (rank : ℕ) (hr : 0 < r) :=
  NeumannPerturbationGraph.Space rank hr × ThirdNeumannOperator.Space rank hr

def potential : Joint rank hr →L[ℝ] NonlinearCoulombData.Space rank 0 r :=
  (neumannDomain (rank := rank) hr).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)

def coefficient : Joint rank hr →L[ℝ] Coefficient rank 0 r :=
  (NeumannPerturbationGraph.coefficient (rank := rank) hr).comp (ContinuousLinearMap.fst ℝ _ _)

def source : Joint rank hr →L[ℝ] ForcingValue rank r :=
  (NeumannPerturbationGraph.source (rank := rank) hr).comp (ContinuousLinearMap.fst ℝ _ _)

def raw (a : Coefficient rank 0 r) (q : Joint rank hr) : ForcingValue rank r :=
  NonlinearCoulombMap.constraint 0 hr a (potential (rank := rank) hr q) +
    coefficientTerm 0 hr (coefficient (rank := rank) hr q)
      (ThirdSobolevAlgebra.exponential 0 hr (-potential (rank := rank) hr q))
      (ThirdSobolevAlgebra.exponential 0 hr (potential (rank := rank) hr q)) +
    sourceTerm 0 hr (source (rank := rank) hr q)
      (ThirdSobolevAlgebra.exponential 0 hr (-potential (rank := rank) hr q))
      (ThirdSobolevAlgebra.exponential 0 hr (potential (rank := rank) hr q))

def gaugeFlux (a : Coefficient rank 0 r) (q : Joint rank hr) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)) :=
  NonlinearCoulombWeakConstraint.gaugeFlux hr a (potential (rank := rank) hr q) +
    NonlinearCoulombConnection.flux 0 hr (coefficient (rank := rank) hr q)
      (ThirdSobolevAlgebra.exponential 0 hr (-potential (rank := rank) hr q))
      (ThirdSobolevAlgebra.exponential 0 hr (potential (rank := rank) hr q))

theorem gaugeFlux_eq (a : Coefficient rank 0 r) (q : Joint rank hr) :
    gaugeFlux hr a q = NonlinearCoulombWeakConstraint.gaugeFlux hr (a+coefficient (rank := rank) hr q) (potential (rank := rank) hr q) := by
  unfold gaugeFlux NonlinearCoulombWeakConstraint.gaugeFlux
  have h := ParametricCoulombConnection.flux_add 0 hr a (coefficient (rank := rank) hr q)
    (ThirdSobolevAlgebra.exponential 0 hr (-potential (rank := rank) hr q))
    (ThirdSobolevAlgebra.exponential 0 hr (potential (rank := rank) hr q))
  exact (add_right_comm _ _ _).trans (congrArg (· + _) h.symm)

theorem full_weak (a : Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) (q : Joint rank hr)
    (w : SobolevTraceLinear.Space rank (0 : Domain) r) :
    inner ℝ (gaugeFlux hr a q) (SobolevTraceLinear.graphGradient w) =
      -inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (raw hr a q))
        (SobolevTraceLinear.graphValue w) := by
  have hbase := NonlinearCoulombNeumann.full_weak hr a ha q.2 w
  have hvar := ParametricCoulombConnection.pairing 0 hr
    (NeumannPerturbationGraph.coefficient (rank := rank) hr q.1) (NeumannPerturbationGraph.source (rank := rank) hr q.1)
    (NeumannPerturbationGraph.variational hr q.1)
    (ThirdSobolevAlgebra.exponential 0 hr (-potential (rank := rank) hr q))
    (ThirdSobolevAlgebra.exponential 0 hr (potential (rank := rank) hr q)) w
  change inner ℝ (NonlinearCoulombWeakConstraint.gaugeFlux hr a (potential (rank := rank) hr q))
    (SobolevTraceLinear.graphGradient w) =
      -inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r))
        (NonlinearCoulombMap.constraint 0 hr a (potential (rank := rank) hr q))) (SobolevTraceLinear.graphValue w) at hbase
  change inner ℝ (NonlinearCoulombConnection.flux 0 hr (coefficient (rank := rank) hr q) _ _)
    (SobolevTraceLinear.graphGradient w) =
      -inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r))
        (coefficientTerm 0 hr (coefficient (rank := rank) hr q) _ _ + sourceTerm 0 hr (source (rank := rank) hr q) _ _))
          (SobolevTraceLinear.graphValue w) at hvar
  let F := NonlinearCoulombMap.constraint 0 hr a (potential (rank := rank) hr q)
  let V := coefficientTerm 0 hr (coefficient (rank := rank) hr q)
    (ThirdSobolevAlgebra.exponential 0 hr (-potential (rank := rank) hr q))
    (ThirdSobolevAlgebra.exponential 0 hr (potential (rank := rank) hr q)) +
    sourceTerm 0 hr (source (rank := rank) hr q)
      (ThirdSobolevAlgebra.exponential 0 hr (-potential (rank := rank) hr q))
      (ThirdSobolevAlgebra.exponential 0 hr (potential (rank := rank) hr q))
  have hraw : raw hr a q = F+V := add_assoc _ _ _
  have hsum : inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (raw hr a q))
      (SobolevTraceLinear.graphValue w) =
      inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) F) (SobolevTraceLinear.graphValue w) +
      inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) V) (SobolevTraceLinear.graphValue w) := by
    rw [hraw,map_add,inner_add_left]
  change inner ℝ (_+_) _ = _
  rw [inner_add_left]
  change inner ℝ _ _ = -inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) F) _ at hbase
  change inner ℝ _ _ = -inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) V) _ at hvar
  exact (congrArg₂ (· + ·) hbase hvar).trans (by rw [hsum]; ring)

theorem compatible (a : Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) (q : Joint rank hr) : integralL (raw hr a q) = 0 := by
  let f := FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (raw hr a q)
  have hz (v : MatrixFiber rank) :
      inner ℝ (NeumannBoundaryData.integralL (domainMeasure (ball (0 : Domain) r)) f) v = 0 := by
    have h := full_weak hr a ha q (SobolevMeanDecomposition.constant v)
    rw [SobolevMeanDecomposition.graphGradient_constant,inner_zero_right,
      SobolevMeanDecomposition.graphValue_constant,NeumannBoundaryData.inner_const] at h
    linarith
  have hf := inner_self_eq_zero.mp (hz _)
  rw [NeumannBoundaryData.integralL_apply] at hf
  rw [integralL_apply]
  exact (integral_congr_ae (FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r))
    (raw hr a q))).symm.trans hf

def constraint (a : Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) (q : Joint rank hr) : Forcing rank r :=
  ⟨raw hr a q,compatible hr a ha q⟩

theorem constraint_eq_project (a : Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) (q : Joint rank hr) :
    constraint hr a ha q = NonlinearCoulombNeumann.project hr (raw hr a q) := by
  apply Subtype.ext
  exact (NonlinearCoulombNeumann.center_eq_self _ (compatible hr a ha q)).symm

theorem raw_analytic (a : Coefficient rank 0 r) (q : Joint rank hr) : AnalyticAt ℝ (raw hr a) q := by
  have hu := (potential (rank := rank) hr).analyticAt q
  have hT := (ThirdSobolevAlgebra.exponential_analytic 0 hr (-potential (rank := rank) hr q)).comp
    (f := fun q => -potential (rank := rank) hr q) hu.neg
  have hS := (ThirdSobolevAlgebra.exponential_analytic 0 hr (potential (rank := rank) hr q)).comp hu
  exact (((NonlinearCoulombMap.constraint_analytic 0 hr a (potential (rank := rank) hr q)).comp hu).add
    (coefficientTerm_analytic 0 hr ((coefficient (rank := rank) hr).analyticAt q) hT hS)).add
      (sourceTerm_analytic 0 hr ((source (rank := rank) hr).analyticAt q) hT hS)

theorem analytic (a : Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) (q : Joint rank hr) :
    AnalyticAt ℝ (constraint hr a ha) q := by
  have hp := ((NonlinearCoulombNeumann.project (rank := rank) hr).analyticAt (raw hr a q)).comp
    (f := raw hr a) (raw_analytic hr a q)
  convert hp using 1
  funext v
  exact constraint_eq_project hr a ha v

theorem hasDivergence (a : Coefficient rank 0 r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a) (q : Joint rank hr) :
    WeakDivergence.HasDivergence (ball (0 : Domain) r) (gaugeFlux hr a q) (raw hr a q) :=
  WeakDivergence.congr_ae
    (NonlinearCoulombWeakConstraint.hasDivergence_of_pairing _ _ (full_weak hr a ha q))
    (EventuallyEq.refl _ _) (FiniteMeasureThree.lower_ae _ _)

end
end YangMillsUniqueness.Spatial.ParametricCoulombNeumann
