import YangMillsUniqueness.Gauge.CoulombNodePerturbation
import YangMillsUniqueness.Gauge.SmoothFamilyLpCurvature
import YangMillsUniqueness.Spatial.PreparedPerturbationH1
import YangMillsUniqueness.Spatial.CoulombFluxFour

/-!
# Actual admissible Coulomb nodes along prepared smooth families

The base physical L4 class and the physical L2 difference are constructed
from the same prepared smooth family. Their literal identifications
specialize the actual H1 action and composed gauge construction. Solved
full H1 tests and the actual L4 flux norm bound give admissibility.
-/

namespace YangMillsUniqueness.Gauge.PreparedNodePerturbation
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment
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
variable {rank : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def family (r : ℝ) (A : X → MatrixConnection rank) : X → MatrixConnection rank :=
  fun t => BoundaryGaugePreparation.prepared r (A t)

theorem smooth (r : ℝ) (A : X → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : X × Domain => A z.1 z.2 i)) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : X × Domain => family r A z.1 z.2 i) :=
  PreparedNeumannPath.prepared_joint_contDiff A hA i

def physical (r : ℝ) (A : X → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : X × Domain => A z.1 z.2 i)) (t : X) :=
  SmoothFamilyLpCurvature.value 0 r (family r A) (smooth r A hA) t

def curvature (r : ℝ) (A : X → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : X × Domain => A z.1 z.2 i)) (t : X) :=
  SmoothFamilyLpCurvature.curvature 0 r (family r A) (smooth r A hA) t

def baseFour (r : ℝ) (A : X → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : X × Domain => A z.1 z.2 i)) (t₀ : X) :
    NeumannPerturbationGraph.Coefficient rank r :=
  FiniteMeasureTop.lower (domainMeasure (ball (0 : Domain) r)) 4
    (SmoothBoundedNeumannData.coefficient (family r A t₀)
      (fun i => (SmoothFamilyLpCurvature.smooth_at (family r A) (smooth r A hA) t₀ i).of_le (by simp)))

theorem baseFour_ae (r : ℝ) (A : X → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : X × Domain => A z.1 z.2 i)) (t₀ : X) :
    baseFour r A hA t₀ =ᵐ[domainMeasure (ball (0 : Domain) r)] physical r A hA t₀ := by
  exact (FiniteMeasureTop.lower_ae _ _ _).trans
    ((SmoothBoundedNeumannData.coefficient_ae (r := r) (family r A t₀)
      (fun i => (SmoothFamilyLpCurvature.smooth_at (family r A) (smooth r A hA) t₀ i).of_le (by simp))).trans
        (SmoothConnectionGauge.valueLp_ae 0 r (family r A t₀)
          (SmoothFamilyLpCurvature.smooth_at (family r A) (smooth r A hA) t₀)).symm)

theorem baseFour_node_ae (r : ℝ) (A : X → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : X × Domain => A z.1 z.2 i)) (t₀ : X)
    {G : ClosedMatrixGroup rank} (Q : DiscreteRelativeGenerator.Node G (0 : Domain) r)
    (hQ : Q.physical=physical r A hA t₀) :
    baseFour r A hA t₀ =ᵐ[domainMeasure (ball (0 : Domain) r)] Q.physical := by
  rw [hQ]
  exact baseFour_ae r A hA t₀

def physicalDifference (r : ℝ) (A : X → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : X × Domain => A z.1 z.2 i)) (t₀ t : X) :=
  physical r A hA t-physical r A hA t₀

theorem physicalDifference_ae (r : ℝ) (A : X → MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : X × Domain => A z.1 z.2 i)) (t₀ t : X) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4,
      physicalDifference r A hA t₀ t x i=PreparedPerturbationH1.difference r A t₀ t x i := by
  filter_upwards [Lp.coeFn_sub (physical r A hA t) (physical r A hA t₀),
    SmoothConnectionGauge.valueLp_ae 0 r (family r A t) (SmoothFamilyLpCurvature.smooth_at (family r A) (smooth r A hA) t),
    SmoothConnectionGauge.valueLp_ae 0 r (family r A t₀) (SmoothFamilyLpCurvature.smooth_at (family r A) (smooth r A hA) t₀)]
      with x hs ht ht₀
  intro i
  exact (congrArg (fun D : CoefficientFiber rank => D i) hs).trans
    (congrArg₂ (fun D E : CoefficientFiber rank => D i-E i) ht ht₀)

variable {r : ℝ} (G : ClosedMatrixGroup rank) (hr : 0 < r)
variable (A : X → MatrixConnection rank)
variable (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z : X × Domain => A z.1 z.2 i))
variable (hLie : ∀ t x i, A t x i ∈ G.lie) (t₀ : X)
variable (Q : DiscreteRelativeGenerator.Node G (0 : Domain) r)
variable (hQ : Q.physical=physical r A hA t₀) (t : X)

def coefficient : NeumannPerturbationGraph.Coefficient rank r :=
  H1NodePerturbationAction.coefficient G hr Q (baseFour r A hA t₀) (baseFour_node_ae r A hA t₀ Q hQ)
    (PreparedNeumannPath.variation G hr A hA hLie t₀ t)

variable (u : LieNeumannSpaces.LieX G hr)
variable (hz : ∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
  inner ℝ (NonlinearCoulombWeakConstraint.gaugeFlux hr (coefficient G hr A hA hLie t₀ Q hQ t) u.val.val)
    (SobolevTraceLinear.graphGradient w)=0)

def connection : SmallCoulombClosure.Representative (rank := rank) 0 r :=
  CoulombNodePerturbation.connection G hr Q (baseFour r A hA t₀) (baseFour_node_ae r A hA t₀ Q hQ)
    (PreparedPerturbationH1.difference r A t₀ t) (fun i => (PreparedPerturbationH1.difference_smooth A hA t₀ t i).of_le (by simp))
    (PreparedNeumannPath.variation G hr A hA hLie t₀ t) (PreparedPerturbationH1.variation_coefficient_ae G hr A hA hLie t₀ t) u hz

theorem connection_two_eq_flux : (connection G hr A hA hLie t₀ Q hQ t u hz).two=
    NonlinearCoulombWeakConstraint.gaugeFlux hr (coefficient G hr A hA hLie t₀ Q hQ t) u.val.val :=
  H1NodePerturbationAction.representative_two_eq_flux G hr Q
    (baseFour r A hA t₀) (baseFour_node_ae r A hA t₀ Q hQ)
    (PreparedPerturbationH1.difference r A t₀ t) (fun i => (PreparedPerturbationH1.difference_smooth A hA t₀ t i).of_le (by simp))
    (PreparedNeumannPath.variation G hr A hA hLie t₀ t) (PreparedPerturbationH1.variation_coefficient_ae G hr A hA hLie t₀ t) u hz

theorem connection_four_eq : (connection G hr A hA hLie t₀ Q hQ t u hz).four=
    CoulombFluxFour.gaugeFlux hr (coefficient G hr A hA hLie t₀ Q hQ t) u.val.val := by
  apply Lp.ext
  filter_upwards [H1NodePerturbationAction.representative_four_formula_ae G hr Q
      (baseFour r A hA t₀) (baseFour_node_ae r A hA t₀ Q hQ)
      (PreparedPerturbationH1.difference r A t₀ t) (fun i => (PreparedPerturbationH1.difference_smooth A hA t₀ t i).of_le (by simp))
      (PreparedNeumannPath.variation G hr A hA hLie t₀ t) (PreparedPerturbationH1.variation_coefficient_ae G hr A hA hLie t₀ t) u hz,
    CoulombFluxFour.gaugeFlux_ae hr (coefficient G hr A hA hLie t₀ Q hQ t) u.val.val] with x hc hf
  exact PiLp.ext fun i => (hc i).trans (hf i).symm

def node : DiscreteRelativeGenerator.Node G (0 : Domain) r :=
  CoulombNodePerturbation.node G hr Q (baseFour r A hA t₀) (baseFour_node_ae r A hA t₀ Q hQ)
    (PreparedPerturbationH1.difference r A t₀ t) (fun i => (PreparedPerturbationH1.difference_smooth A hA t₀ t i).of_le (by simp))
    (PreparedNeumannPath.variation G hr A hA hLie t₀ t) (PreparedPerturbationH1.variation_coefficient_ae G hr A hA hLie t₀ t) u hz
    (physicalDifference r A hA t₀ t) (physicalDifference_ae r A hA t₀ t)

include hQ in
theorem physical_eq : Q.physical+physicalDifference r A hA t₀ t=physical r A hA t := by
  change Q.physical+(physical r A hA t-physical r A hA t₀)=physical r A hA t
  rw [hQ]
  abel

include hz in
theorem admits {ρ : ℝ}
    (hsmall : ‖CoulombFluxFour.gaugeFlux hr (coefficient G hr A hA hLie t₀ Q hQ t) u.val.val‖≤ρ) :
    SmallGaugeBranch.Admits G (0 : Domain) r ρ (physical r A hA t) (curvature r A hA t) := by
  have hsmall' : ‖(connection G hr A hA hLie t₀ Q hQ t u hz).four‖≤ρ :=
    (congrArg norm (connection_four_eq G hr A hA hLie t₀ Q hQ t u hz)).trans_le hsmall
  exact CoulombNodePerturbation.admits_smooth G hr Q (baseFour r A hA t₀) (baseFour_node_ae r A hA t₀ Q hQ)
    (PreparedPerturbationH1.difference r A t₀ t) (fun i => (PreparedPerturbationH1.difference_smooth A hA t₀ t i).of_le (by simp))
    (PreparedNeumannPath.variation G hr A hA hLie t₀ t) (PreparedPerturbationH1.variation_coefficient_ae G hr A hA hLie t₀ t) u hz
    (physicalDifference r A hA t₀ t) (physicalDifference_ae r A hA t₀ t)
    (family r A t) (SmoothFamilyLpCurvature.smooth_at (family r A) (smooth r A hA) t) (physical_eq G A hA t₀ Q hQ t) hsmall'

end
end YangMillsUniqueness.Gauge.PreparedNodePerturbation
