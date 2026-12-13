import YangMillsUniqueness.Gauge.ThirdCoulombGaugeIdentity
import YangMillsUniqueness.Spatial.H1NodePerturbationAction
import YangMillsUniqueness.Spatial.SmoothH1ConnectionData

/-!
# Actual perturbed Coulomb nodes with the composed original gauge

A solved local full-H1 Coulomb equation constructs an H1 connection,
the literal product of the original and exponential gauges, its weak
first-order equation and proper Lie values. For smooth physical data,
curvature covariance and admissibility follow from the constructed fields
and the stated norm bound, without a target node or curvature-law premise.
-/

namespace YangMillsUniqueness.Gauge.CoulombNodePerturbation
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment SobolevGroupGauge
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (G : ClosedMatrixGroup rank) (hr : 0 < r)
variable (P : DiscreteRelativeGenerator.Node G (0 : Domain) r)
variable (A4 : NeumannPerturbationGraph.Coefficient rank r)
variable (hA4 : A4 =ᵐ[domainMeasure (ball (0 : Domain) r)] P.physical)
variable (B : MatrixConnection rank) (hB : ∀ i, ContDiff ℝ 1 (fun x => B x i))
variable (p : BoundedNeumannPerturbationGraph.LieSpace G hr)
variable (hp : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4,
  BoundedNeumannPerturbationGraph.coefficient hr p.val x i=B x i)
variable (u : LieNeumannSpaces.LieX G hr)
variable (hz : ∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
  inner ℝ (NonlinearCoulombWeakConstraint.gaugeFlux hr (H1NodePerturbationAction.coefficient G hr P A4 hA4 p) u.val.val)
    (SobolevTraceLinear.graphGradient w)=0)

def correctionGauge : Data G (0 : Domain) r :=
  ThirdSobolevGroupGauge.exponential 0 hr G u.val.val (LieNeumannSpaces.value_mem G hr u)

def composedGauge : Data G (0 : Domain) r := (GaugeNodeAssembly.ofNode P).compose hr (correctionGauge G hr u)

def connection : SmallCoulombClosure.Representative (rank := rank) 0 r :=
  H1NodePerturbationAction.representative G hr P A4 hA4 B hB p hp u hz

theorem composed_equation
    (B2 : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)))
    (hB2 : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, B2 x i=B x i) :
    (composedGauge G hr P u).gauged (P.physical+B2)=
      (connection G hr P A4 hA4 B hB p hp u hz).two := by
  have hb : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4,
      NeumannPerturbationGraph.lieCoefficient G hr (BoundedGaugeConjugationLie.ofNode G hr P A4 hA4 p) x i=
        MatrixFiber.transpose (P.gauge.val x)*B2 x i*P.gauge.val x := by
    filter_upwards [BoundedGaugeConjugationLie.ofNode_coefficient_ae G hr P A4 hA4 p,hp,hB2] with x hc hp hB
    intro i
    exact (hc i).trans (by rw [hp i,← hB i])
  exact (ThirdCoulombGaugeIdentity.composed_gauged hr G P B2 _ hb u.val.val
    (LieNeumannSpaces.value_mem G hr u)).trans
      (H1NodePerturbationAction.representative_two_eq_flux G hr P A4 hA4 B hB p hp u hz).symm

def node (B2 : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)))
    (hB2 : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, B2 x i=B x i) :
    DiscreteRelativeGenerator.Node G (0 : Domain) r :=
  GaugeNodeAssembly.node (composedGauge G hr P u) (P.physical+B2)
    (connection G hr P A4 hA4 B hB p hp u hz)
    (H1NodePerturbationAction.representative_lie G hr P A4 hA4 B hB p hp u hz)
    (composed_equation G hr P A4 hA4 B hB p hp u hz B2 hB2)

theorem admits_smooth
    (B2 : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)))
    (hB2 : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, B2 x i=B x i)
    (N : MatrixConnection rank) (hN : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => N x i))
    (hphysical : P.physical+B2=SmoothConnectionGauge.valueLp 0 r N hN)
    {ρ : ℝ} (hsmall : ‖(connection G hr P A4 hA4 B hB p hp u hz).four‖≤ρ) :
    SmallGaugeBranch.Admits G (0 : Domain) r ρ (SmoothConnectionGauge.valueLp 0 r N hN)
      (SmoothConnectionGauge.curvatureLp 0 r N hN) := by
  let q := SmoothH1ConnectionData.values (r := r) 0 N (fun i => (hN i).of_le (by simp))
  let D := SmoothH1ConnectionData.gradient (r := r) 0 N (fun i => (hN i).of_le (by simp))
  have hw := SmoothH1ConnectionData.weak_gradient (r := r) 0 N (fun i => (hN i).of_le (by simp))
  have he : (composedGauge G hr P u).gauged (WeakConnectionSobolev.valueTwo q)=
      (connection G hr P A4 hA4 B hB p hp u hz).two := by
    rw [show WeakConnectionSobolev.valueTwo q=SmoothConnectionGauge.valueLp 0 r N hN from
      SmoothH1ConnectionData.valueTwo_eq 0 N hN,← hphysical]
    exact composed_equation G hr P A4 hA4 B hB p hp u hz B2 hB2
  have h := GaugeNodeAssembly.admits hr (composedGauge G hr P u) q D hw
    (connection G hr P A4 hA4 B hB p hp u hz)
    (H1NodePerturbationAction.representative_lie G hr P A4 hA4 B hB p hp u hz) he hsmall
  rw [show WeakConnectionSobolev.valueTwo q=SmoothConnectionGauge.valueLp 0 r N hN from
    SmoothH1ConnectionData.valueTwo_eq 0 N hN,
    show WeakConnectionSobolev.curvature 0 hr q D hw=SmoothConnectionGauge.curvatureLp 0 r N hN from
      SmoothH1ConnectionData.curvature_eq 0 hr N hN] at h
  exact h

end
end YangMillsUniqueness.Gauge.CoulombNodePerturbation
