import YangMillsUniqueness.Spatial.H1CoulombGaugeAction
import YangMillsUniqueness.Spatial.BoundedGaugePerturbationH1

/-!
# The actual H1 input and Coulomb representative near an existing node

The original node coefficients and the actual conjugated smooth physical
variation give an H1 sum. Its L4 class is exactly the coefficient used
by the constructed physical parameter graph. The solved full H1 tests
therefore construct a genuine normal Coulomb H1/L4 representative.
-/

namespace YangMillsUniqueness.Spatial.H1NodePerturbationAction
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (G : ClosedMatrixGroup rank) (hr : 0 < r)
variable (P : DiscreteRelativeGenerator.Node G (0 : Domain) r)
variable (A : NeumannPerturbationGraph.Coefficient rank r)
variable (hA : A =ᵐ[domainMeasure (ball (0 : Domain) r)] P.physical)
variable (B : MatrixConnection rank) (hB : ∀ i, ContDiff ℝ 1 (fun x => B x i))

def values : Values (rank := rank) (0 : Domain) r := fun i =>
  P.connection.values i+BoundedGaugePerturbationH1.values 0 hr (BoundedCriticalGaugeField.ofNode P A hA) B hB i

def gradients : Gradients (rank := rank) (0 : Domain) r := fun i =>
  P.connection.gradient i+BoundedGaugePerturbationH1.gradients 0 hr (BoundedCriticalGaugeField.ofNode P A hA) B hB i

theorem weak_gradients (i : Fin 4) :
    WeakGradient (ball (0 : Domain) r) (values G hr P A hA B hB i) (gradients G hr P A hA B hB i) := by
  apply SmoothWeakGradient.weakGradient_congr
    (ThirdSobolevProductWeakCalculus.weakGradient_add (P.connection.weak_gradient i)
      (BoundedGaugePerturbationH1.weak_gradients 0 hr (BoundedCriticalGaugeField.ofNode P A hA) B hB i))
  · exact (Lp.coeFn_add _ _).symm
  · exact (Lp.coeFn_add _ _).symm

variable (p : BoundedNeumannPerturbationGraph.LieSpace G hr)
variable (hp : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4,
  BoundedNeumannPerturbationGraph.coefficient hr p.val x i=B x i)

def coefficient : NeumannPerturbationGraph.Coefficient rank r :=
  P.connection.four+NeumannPerturbationGraph.lieCoefficient G hr (BoundedGaugeConjugationLie.ofNode G hr P A hA p)

include hp in
theorem coefficient_ae : coefficient G hr P A hA p =ᵐ[domainMeasure (ball (0 : Domain) r)]
    coefficientField (values G hr P A hA B hB) := by
  have hb : NeumannPerturbationGraph.lieCoefficient G hr (BoundedGaugeConjugationLie.ofNode G hr P A hA p)
      =ᵐ[domainMeasure (ball (0 : Domain) r)]
        coefficientField (BoundedGaugePerturbationH1.values 0 hr (BoundedCriticalGaugeField.ofNode P A hA) B hB) := by
    rw [← BoundedGaugePerturbationH1.coefficientFour_eq_ofNode hr G P A hA B hB p hp]
    filter_upwards [BoundedGaugePerturbationH1.coefficientFour_ae 0 hr (BoundedCriticalGaugeField.ofNode P A hA) B hB,
      ae_all_iff.mpr (BoundedGaugePerturbationH1.values_ae 0 hr (BoundedCriticalGaugeField.ofNode P A hA) B hB)]
        with x hf hv
    exact PiLp.ext fun i => (hf i).trans (hv i).symm
  filter_upwards [Lp.coeFn_add P.connection.four
      (NeumannPerturbationGraph.lieCoefficient G hr (BoundedGaugeConjugationLie.ofNode G hr P A hA p)),
    P.connection.four_ae,hb,ae_all_iff.mpr (fun i => Lp.coeFn_add (P.connection.values i)
      (BoundedGaugePerturbationH1.values 0 hr (BoundedCriticalGaugeField.ofNode P A hA) B hB i))]
        with x ha hbase hv hsum
  change (P.connection.four+NeumannPerturbationGraph.lieCoefficient G hr
    (BoundedGaugeConjugationLie.ofNode G hr P A hA p)) x = _
  rw [ha]
  apply PiLp.ext
  intro i
  exact (congrArg₂ (fun v w : CoefficientFiber rank => v i+w i) hbase hv).trans (hsum i).symm

theorem coefficient_lie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4,
    coefficient G hr P A hA p x i ∈ G.lie := by
  filter_upwards [P.lie,NeumannPerturbationGraph.coefficient_mem G hr (BoundedGaugeConjugationLie.ofNode G hr P A hA p),
    Lp.coeFn_add P.connection.four
      (NeumannPerturbationGraph.lieCoefficient G hr (BoundedGaugeConjugationLie.ofNode G hr P A hA p))]
        with x hbase hv hs
  intro i
  change (P.connection.four+NeumannPerturbationGraph.lieCoefficient G hr
    (BoundedGaugeConjugationLie.ofNode G hr P A hA p)) x i ∈ G.lie
  rw [hs]
  exact G.lie.add_mem (hbase i) (hv i)

variable (u : LieNeumannSpaces.LieX G hr)
variable (hz : ∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
  inner ℝ (NonlinearCoulombWeakConstraint.gaugeFlux hr (coefficient G hr P A hA p) u.val.val)
    (SobolevTraceLinear.graphGradient w)=0)

def representative : SmallCoulombClosure.Representative (rank := rank) 0 r :=
  H1CoulombGaugeAction.representative hr G (values G hr P A hA B hB) (gradients G hr P A hA B hB)
    (weak_gradients G hr P A hA B hB) (coefficient G hr P A hA p)
    (coefficient_ae G hr P A hA B hB p hp) u hz

theorem representative_two_eq_flux :
    (representative G hr P A hA B hB p hp u hz).two =
      NonlinearCoulombWeakConstraint.gaugeFlux hr (coefficient G hr P A hA p) u.val.val :=
  H1CoulombGaugeAction.representative_two_eq_flux hr G _ _ _ _ _ _ _

theorem representative_four_eq_flux_ae :
    (representative G hr P A hA B hB p hp u hz).four =ᵐ[domainMeasure (ball (0 : Domain) r)]
      NonlinearCoulombWeakConstraint.gaugeFlux hr (coefficient G hr P A hA p) u.val.val := by
  let C := representative G hr P A hA B hB p hp u hz
  have he : FiniteMeasureLp.fourToTwo (domainMeasure (ball (0 : Domain) r)) C.four =
      NonlinearCoulombWeakConstraint.gaugeFlux hr (coefficient G hr P A hA p) u.val.val :=
    C.fourToTwo.trans (representative_two_eq_flux G hr P A hA B hB p hp u hz)
  exact (he ▸ FiniteMeasureLp.fourToTwo_ae (domainMeasure (ball (0 : Domain) r)) C.four).symm

theorem representative_four_formula_ae :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4,
      (representative G hr P A hA B hB p hp u hz).four x i =
        ThirdSobolevGraph.value (ball (0 : Domain) r) (ThirdSobolevAlgebra.exponential 0 hr (-u.val.val)) x*
          coefficient G hr P A hA p x i*
          ThirdSobolevGraph.value (ball (0 : Domain) r) (ThirdSobolevAlgebra.exponential 0 hr u.val.val) x+
        ThirdSobolevGraph.value (ball (0 : Domain) r) (ThirdSobolevAlgebra.exponential 0 hr (-u.val.val)) x*
          ThirdSobolevGraph.gradient (ball (0 : Domain) r) (ThirdSobolevAlgebra.exponential 0 hr u.val.val) x i := by
  filter_upwards [representative_four_eq_flux_ae G hr P A hA B hB p hp u hz,
    NonlinearCoulombWeakConstraint.gaugeFlux_ae hr (coefficient G hr P A hA p) u.val.val] with x hc hf
  intro i
  exact (congrArg (fun v : CoefficientFiber rank => v i) hc).trans (hf i)

theorem representative_lie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4,
    (representative G hr P A hA B hB p hp u hz).four x i ∈ G.lie :=
  H1CoulombGaugeAction.representative_lie hr G _ _ _ _ _ (coefficient_lie G hr P A hA p) _ _

end
end YangMillsUniqueness.Spatial.H1NodePerturbationAction
