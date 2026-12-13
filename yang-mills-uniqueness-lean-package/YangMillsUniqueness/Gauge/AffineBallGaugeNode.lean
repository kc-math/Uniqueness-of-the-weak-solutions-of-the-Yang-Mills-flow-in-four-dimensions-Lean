import YangMillsUniqueness.Spatial.AffineBallLp
import YangMillsUniqueness.Spatial.AffineBallWeakGradientLp
import YangMillsUniqueness.Spatial.AffineBallCoulomb
import YangMillsUniqueness.Gauge.GaugeNodeAssembly

/-!
# Actual Coulomb nodes transported from the unit four-ball

The connection, its full H1 derivatives, the critical L4 class and the
full weak normal Coulomb condition are transported by the same affine
map. The group-valued gauge and its literal weak first-order equation
are retained. No target regularity or curvature covariance is assumed.
-/

namespace YangMillsUniqueness.Gauge.AffineBallGaugeNode
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r) (G : ClosedMatrixGroup rank)
variable (Pu : DiscreteRelativeGenerator.Node G (0 : Domain) 1)

def values : Values (rank := rank) c r := fun i =>
  r⁻¹ • AffineBallLp.push c hr 2 (Pu.connection.values i)

def gradients : Gradients (rank := rank) c r := fun i =>
  r⁻¹^2 • AffineBallLp.push c hr 2 (Pu.connection.gradient i)

def four : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)) :=
  r⁻¹ • AffineBallLp.push c hr 4 Pu.connection.four

theorem weak_gradients (i : Fin 4) :
    WeakGradient (ball c r) (values c hr G Pu i) (gradients c hr G Pu i) := by
  simpa only [values,gradients,pow_two] using
    AffineBallWeakGradient.weakGradient_push_scaled c hr r⁻¹ (Pu.connection.values i)
      (Pu.connection.gradient i) (Pu.connection.weak_gradient i)

theorem values_ae : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i : Fin 4,
    values c hr G Pu i x = r⁻¹ • Pu.connection.values i (AffineBallLp.backward c r x) := by
  filter_upwards [ae_all_iff.mpr (fun i => Lp.coeFn_smul r⁻¹ (AffineBallLp.push c hr 2 (Pu.connection.values i))),
    ae_all_iff.mpr (fun i => AffineBallLp.push_ae c hr 2 (Pu.connection.values i))] with x hs hp
  intro i
  exact (hs i).trans (congrArg (r⁻¹ • ·) (hp i))

theorem four_ae : four c hr G Pu =ᵐ[domainMeasure (ball c r)] coefficientField (values c hr G Pu) := by
  filter_upwards [Lp.coeFn_smul r⁻¹ (AffineBallLp.push c hr 4 Pu.connection.four),
    AffineBallLp.push_ae c hr 4 Pu.connection.four,AffineBallLp.ae_backward c hr Pu.connection.four_ae,
    values_ae c hr G Pu] with x hs hp hf hv
  change (r⁻¹ • AffineBallLp.push c hr 4 Pu.connection.four) x = _
  rw [hs]
  apply PiLp.ext
  intro i
  change r⁻¹ • (AffineBallLp.push c hr 4 Pu.connection.four x i) = _
  exact (congrArg (fun v : CoefficientFiber rank => r⁻¹ • v i) (hp.trans hf)).trans (hv i).symm

theorem four_coulomb : WeakNormalCoulomb (ball c r) (four c hr G Pu) := by
  have hu : WeakNormalCoulomb (ball (0 : Domain) 1) Pu.connection.four :=
    WeakCoulombSubtraction.weakNormalCoulomb_congr Pu.connection.coulomb Pu.connection.four_ae.symm
  exact AffineBallCoulomb.weakNormalCoulomb_push c hr Pu.connection.four hu

def connection : SmallCoulombClosure.Representative (rank := rank) c r where
  values := values c hr G Pu
  gradient := gradients c hr G Pu
  four := four c hr G Pu
  weak_gradient := weak_gradients c hr G Pu
  four_ae := four_ae c hr G Pu
  coulomb := WeakCoulombSubtraction.weakNormalCoulomb_congr (four_coulomb c hr G Pu) (four_ae c hr G Pu)

theorem connection_four_norm : ‖(connection c hr G Pu).four‖=‖Pu.connection.four‖ := by
  change ‖r⁻¹ • AffineBallLp.push c hr 4 Pu.connection.four‖=‖Pu.connection.four‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),AffineBallLp.norm_push_four]
  rw [← mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]

theorem connection_two_ae : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i : Fin 4,
    (connection c hr G Pu).two x i=r⁻¹ • Pu.connection.two (AffineBallLp.backward c r x) i := by
  filter_upwards [(connection c hr G Pu).two_ae,values_ae c hr G Pu,
    AffineBallLp.ae_backward c hr Pu.connection.two_ae] with x ht hv hu
  intro i
  exact (congrArg (fun v : CoefficientFiber rank => v i) ht).trans
    ((hv i).trans (congrArg (fun v : CoefficientFiber rank => r⁻¹ • v i) hu).symm)

theorem connection_lie : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i : Fin 4,
    (connection c hr G Pu).four x i ∈ G.lie := by
  filter_upwards [Lp.coeFn_smul r⁻¹ (AffineBallLp.push c hr 4 Pu.connection.four),
    AffineBallLp.push_ae c hr 4 Pu.connection.four,AffineBallLp.ae_backward c hr Pu.lie] with x hs hp hLie
  intro i
  change (r⁻¹ • AffineBallLp.push c hr 4 Pu.connection.four) x i ∈ G.lie
  rw [hs]
  exact G.lie.smul_mem r⁻¹ (by rw [hp]; exact hLie i)

def gauge : ClosedGroupLogarithmLp.Value (μ := domainMeasure (ball c r)) G :=
  ⟨AffineBallLp.push c hr 2 Pu.gauge.val,by
    filter_upwards [AffineBallLp.push_ae c hr 2 Pu.gauge.val,AffineBallLp.ae_backward c hr Pu.gauge.property] with x hp hG
    rw [hp]
    exact hG⟩

theorem gauge_ae : (gauge c hr G Pu).val =ᵐ[domainMeasure (ball c r)]
    fun x => Pu.gauge.val (AffineBallLp.backward c r x) :=
  AffineBallLp.push_ae c hr 2 Pu.gauge.val

def derivative : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  r⁻¹ • AffineBallLp.push c hr 2 Pu.derivative

theorem weak_gradient : WeakGradient (ball c r) (gauge c hr G Pu).val (derivative c hr G Pu) :=
  AffineBallWeakGradient.weakGradient_push c hr Pu.gauge.val Pu.derivative Pu.weak_gradient

theorem derivative_ae : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i : Fin 4,
    derivative c hr G Pu x i=r⁻¹ • Pu.derivative (AffineBallLp.backward c r x) i := by
  filter_upwards [Lp.coeFn_smul r⁻¹ (AffineBallLp.push c hr 2 Pu.derivative),AffineBallLp.push_ae c hr 2 Pu.derivative]
    with x hs hp
  intro i
  exact congrArg (fun v : CoefficientFiber rank => v i) (hs.trans (congrArg (r⁻¹ • ·) hp))

private theorem scaled_first_order (hr : 0 < r) (s d a A : MatrixFiber rank)
    (hd : d=s*a-(r • A)*s) : r⁻¹ • d=s*(r⁻¹ • a)-A*s := by
  rw [hd,smul_sub]
  simp only [mul_smul_comm,smul_mul_assoc,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

variable (A2 : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
variable (hPu : Pu.physical=r • AffineBallLp.pull c hr 2 A2)

include hPu in
theorem first_order : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i : Fin 4,
    derivative c hr G Pu x i=(gauge c hr G Pu).val x*(connection c hr G Pu).two x i-
      A2 x i*(gauge c hr G Pu).val x := by
  have hA : ∀ᵐ y ∂domainMeasure (ball (0 : Domain) 1),
      Pu.physical y=r • A2 (AffineBallLp.forward c r y) := by
    filter_upwards [Lp.coeFn_smul r (AffineBallLp.pull c hr 2 A2),AffineBallLp.pull_ae c hr 2 A2] with y hs hp
    exact (congrArg (fun f : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) 1)) => f y) hPu).trans
      (hs.trans (congrArg (r • ·) hp))
  filter_upwards [derivative_ae c hr G Pu,AffineBallLp.push_ae c hr 2 Pu.gauge.val,
    connection_two_ae c hr G Pu,AffineBallLp.ae_backward c hr Pu.derivative_ae,AffineBallLp.ae_backward c hr hA]
      with x hD hS ha hd hA
  rw [AffineBallLp.forward_backward c hr] at hA
  intro i
  have hAi : Pu.physical (AffineBallLp.backward c r x) i=r • A2 x i :=
    congrArg (fun v : CoefficientFiber rank => v i) hA
  have hdi := hd i
  rw [hAi] at hdi
  change _=(AffineBallLp.push c hr 2 Pu.gauge.val x)*_ - _*(AffineBallLp.push c hr 2 Pu.gauge.val x)
  rw [hD i,hS,ha i]
  exact scaled_first_order hr _ _ _ _ hdi

def node (A2 : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (Pu : DiscreteRelativeGenerator.Node G (0 : Domain) 1)
    (hPu : Pu.physical=r • AffineBallLp.pull c hr 2 A2) : DiscreteRelativeGenerator.Node G c r where
  gauge := gauge c hr G Pu
  physical := A2
  connection := connection c hr G Pu
  weak_equation := SmoothWeakGradient.weakGradient_congr (weak_gradient c hr G Pu) (EventuallyEq.refl _ _)
    (by filter_upwards [first_order c hr G Pu A2 hPu] with x hx; exact PiLp.ext hx)
  lie := connection_lie c hr G Pu

@[simp] theorem node_physical : (node c hr G A2 Pu hPu).physical=A2 := rfl

theorem node_four_norm : ‖(node c hr G A2 Pu hPu).connection.four‖=‖Pu.connection.four‖ :=
  connection_four_norm c hr G Pu

theorem node_gauge_ae : (node c hr G A2 Pu hPu).gauge.val =ᵐ[domainMeasure (ball c r)]
    fun x => Pu.gauge.val (AffineBallLp.backward c r x) := gauge_ae c hr G Pu

theorem node_derivative : (node c hr G A2 Pu hPu).derivative=derivative c hr G Pu := by
  apply Lp.ext
  filter_upwards [(node c hr G A2 Pu hPu).derivative_ae,first_order c hr G Pu A2 hPu] with x hN hD
  exact PiLp.ext fun i => (hN i).trans (hD i).symm

end
end YangMillsUniqueness.Gauge.AffineBallGaugeNode
