import YangMillsUniqueness.Analysis.DiscreteRelativeGenerator

/-!
# The exact connection difference from two actual spatial gauges

The forced relative-gauge equation gives a literal finite-difference
identity for the two Coulomb connections. The normalized relative gauge
has its actual weak derivative and the static physical-increment bound.
This is the spatial identity used for time differences; no time
differentiation of a spatial gauge equation is assumed.
-/

namespace YangMillsUniqueness.Spatial.RelativeGaugeDifference

noncomputable section
open MeasureTheory Geometry Filter Set Metric
open WeakCoulombAlignment DiscreteRelativeGenerator
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ} (G : ClosedMatrixGroup rank)
    (R S : Node G c r)

def value (h : ℝ) : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  h⁻¹ • RelativeGaugeSobolev.increment G R.gauge S.gauge

def derivative (h : ℝ) : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  h⁻¹ • RelativeGaugeSobolev.gradient G R.gauge S.gauge R.derivative S.derivative

theorem value_ae (h : ℝ) : value G R S h =ᵐ[domainMeasure (ball c r)]
    fun x => h⁻¹ • (RelativeGaugeSobolev.relative G R.gauge S.gauge x-1) := by
  filter_upwards [Lp.coeFn_smul h⁻¹ (RelativeGaugeSobolev.increment G R.gauge S.gauge),
    RelativeGaugeSobolev.increment_ae G R.gauge S.gauge] with x hx hi
  exact hx.trans (congrArg (h⁻¹ • ·) hi)

theorem norm_value (h : ℝ) : ‖value G R S h‖ = ‖h⁻¹ • (S.gauge.val-R.gauge.val)‖ := by
  rw [value, norm_smul, RelativeGaugeSobolev.norm_increment, norm_smul]

theorem weakGradient (hr : 0 < r) (h : ℝ) :
    WeakGradient (ball c r) (value G R S h) (derivative G R S h) := by
  have hw := RelativeGaugeSobolev.weakGradient_increment G R.gauge S.gauge hr
    R.derivative S.derivative R.weak_gradient S.weak_gradient
  let U := ball c r
  let z : WeakSobolevClosed.Ambient (rank := rank) U :=
    WithLp.toLp 2 (RelativeGaugeSobolev.increment G R.gauge S.gauge,
      RelativeGaugeSobolev.gradient G R.gauge S.gauge R.derivative S.derivative)
  have hm : z ∈ WeakSobolevClosed.weakGraph (rank := rank) U :=
    (WeakSobolevClosed.mem_weakGraph_iff (rank := rank) U z).mpr hw
  have hs : h⁻¹ • z ∈ WeakSobolevClosed.weakGraph (rank := rank) U :=
    (WeakSobolevClosed.weakGraph (rank := rank) U).smul_mem h⁻¹ hm
  exact (WeakSobolevClosed.mem_weakGraph_iff (rank := rank) U (h⁻¹ • z)).mp hs

theorem norm_derivative_le (hr : 0 < r) (h : ℝ)
    (hsmall : (17*(SmoothBallSobolev.smoothConstant : ℝ))*
      (‖R.connection.four‖+‖S.connection.four‖) ≤ 1/2) :
    ‖derivative G R S h‖ ≤ 2*‖h⁻¹ • (S.physical-R.physical)‖ := by
  have hg := RelativeGaugeStability.norm_gradient_le_physical_difference hr G R.gauge S.gauge
    R.derivative S.derivative R.physical S.physical R.connection S.connection
    R.weak_gradient S.weak_gradient R.derivative_ae S.derivative_ae R.lie S.lie hsmall
  rw [norm_sub_rev R.physical] at hg
  rw [derivative, norm_smul, norm_smul]
  nlinarith [mul_le_mul_of_nonneg_left hg (norm_nonneg h⁻¹)]

private theorem difference_algebra (α : ℝ) (Q D R' S A B a b : MatrixFiber rank)
    (hD : D = Q*b-a*Q+R'*(A-B)*S) :
    α • (b-a) = α • D + (a*(α • (Q-1))-(α • (Q-1))*b) + R'*(α • (B-A))*S := by
  rw [hD]
  simp only [smul_add, smul_sub, mul_sub, sub_mul, one_mul, mul_one,
    Reuse.mul_real_smul, Reuse.real_smul_mul]
  module

theorem equation (hr : 0 < r) (h : ℝ) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
      h⁻¹ • (S.connection.two x i-R.connection.two x i) =
        derivative G R S h x i+
          (R.connection.two x i*value G R S h x-value G R S h x*S.connection.two x i)+
          MatrixFiber.transpose (R.gauge.val x)*(h⁻¹ • (S.physical x i-R.physical x i))*S.gauge.val x := by
  filter_upwards [RelativeGaugeSobolev.forced_equation G R.gauge S.gauge hr
    R.derivative S.derivative R.physical S.physical R.connection.two S.connection.two
    R.weak_gradient R.derivative_ae S.derivative_ae, value_ae G R S h,
    Lp.coeFn_smul h⁻¹ (RelativeGaugeSobolev.gradient G R.gauge S.gauge R.derivative S.derivative)] with x hf hv hd
  intro i
  change (derivative G R S h) x = _ at hd
  rw [hv, hd]
  simpa only [Pi.smul_apply, PiLp.smul_apply] using
    difference_algebra h⁻¹ _ _ _ _ _ _ _ _ (hf i)

end
end YangMillsUniqueness.Spatial.RelativeGaugeDifference
