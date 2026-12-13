import YangMillsUniqueness.Gauge.ThirdSobolevGroupGauge
import YangMillsUniqueness.Gauge.GaugeNodeAssembly
import YangMillsUniqueness.Spatial.ParametricCoulombNeumann

/-!
# The actual nonlinear Coulomb flux is the composed weak gauge action

The W2,3 exponential acts on the same L2 field. At a genuine base node,
adding a physical perturbation and then applying the correction is the
actual product of the original and exponential weak gauges. No target
H1 regularity or composed-gauge identification is postulated.
-/

namespace YangMillsUniqueness.Gauge.ThirdCoulombGaugeIdentity
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph SobolevGroupGauge
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (hr : 0 < r) (G : ClosedMatrixGroup rank)

theorem exponential_gauged (a : NonlinearCoulombData.Coefficient rank 0 r)
    (u : NonlinearCoulombGeometric.Strong rank r)
    (hu : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), value (ball (0 : Domain) r) u x ∈ G.lie) :
    (ThirdSobolevGroupGauge.exponential 0 hr G u hu).gauged
      (FiniteMeasureLp.fourToTwo (domainMeasure (ball (0 : Domain) r)) a)=
      NonlinearCoulombWeakConstraint.gaugeFlux hr a u := by
  apply Lp.ext
  filter_upwards [(ThirdSobolevGroupGauge.exponential 0 hr G u hu).gauged_ae
      (FiniteMeasureLp.fourToTwo (domainMeasure (ball (0 : Domain) r)) a),
    FiniteMeasureLp.fourToTwo_ae (domainMeasure (ball (0 : Domain) r)) a,
    ThirdSobolevGroupGauge.value_ae 0 hr G u hu,ThirdSobolevGroupGauge.derivative_ae 0 hr G u hu,
    ThirdSobolevGroupGauge.transpose_ae 0 hr G u hu,
    NonlinearCoulombWeakConstraint.gaugeFlux_ae hr a u] with x hg ha hv hd ht hf
  apply PiLp.ext
  intro i
  rw [hg i,ha,ht,hv,hd,hf i]
  exact add_comm _ _

theorem base_perturbation (P : DiscreteRelativeGenerator.Node G 0 r)
    (B : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)))
    (b : NonlinearCoulombData.Coefficient rank 0 r)
    (hb : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i,
      b x i=MatrixFiber.transpose (P.gauge.val x)*B x i*P.gauge.val x) :
    (GaugeNodeAssembly.ofNode P).gauged (P.physical+B)=
      FiniteMeasureLp.fourToTwo (domainMeasure (ball (0 : Domain) r)) (P.connection.four+b) := by
  rw [SobolevGroupGauge.Data.gauged_add,GaugeNodeAssembly.ofNode_gauged,map_add,P.connection.fourToTwo]
  congr 1
  apply Lp.ext
  filter_upwards [FixedOrthogonalConjugation.coefficient_ae P.gauge.val
      (GaugeNodeAssembly.ofNode P).orthogonal B,
    FiniteMeasureLp.fourToTwo_ae (domainMeasure (ball (0 : Domain) r)) b,hb] with x hc hl hb
  apply PiLp.ext
  intro i
  rw [hl,hb i]
  exact congrArg (fun v : CoefficientFiber rank => v i) hc

theorem composed_gauged (P : DiscreteRelativeGenerator.Node G 0 r)
    (B : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)))
    (b : NonlinearCoulombData.Coefficient rank 0 r)
    (hb : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i,
      b x i=MatrixFiber.transpose (P.gauge.val x)*B x i*P.gauge.val x)
    (u : NonlinearCoulombGeometric.Strong rank r)
    (hu : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), value (ball (0 : Domain) r) u x ∈ G.lie) :
    ((GaugeNodeAssembly.ofNode P).compose hr (ThirdSobolevGroupGauge.exponential 0 hr G u hu)).gauged
      (P.physical+B)=NonlinearCoulombWeakConstraint.gaugeFlux hr (P.connection.four+b) u := by
  rw [SobolevGroupGauge.Data.gauged_compose,base_perturbation G P B b hb,exponential_gauged hr G]

end
end YangMillsUniqueness.Gauge.ThirdCoulombGaugeIdentity
