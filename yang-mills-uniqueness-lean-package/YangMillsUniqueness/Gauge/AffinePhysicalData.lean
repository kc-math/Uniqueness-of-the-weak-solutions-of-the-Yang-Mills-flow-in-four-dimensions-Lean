import YangMillsUniqueness.Geometry.AffineConnection
import YangMillsUniqueness.Spatial.AffineBallLp
import YangMillsUniqueness.Gauge.SmoothConnectionGaugeData

/-!
# Actual physical connection and curvature classes under affine scaling

The smooth affine one-form is identified with the genuine restricted
Lp pullback. Its curvature has the square factor, and its L2 norm is
exactly invariant in four dimensions. This transfers the unit-ball
curvature hypothesis without a radius-dependent loss.
-/

namespace YangMillsUniqueness.Gauge.AffinePhysicalData
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0<r)
variable (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))

theorem valueLp_eq :
    SmoothConnectionGauge.valueLp 0 1 (AffineConnection.connection c r A)
      (AffineConnection.contDiff_connection c r A hA)=
      r • AffineBallLp.pull c hr 2 (SmoothConnectionGauge.valueLp c r A hA) := by
  apply Lp.ext
  filter_upwards [SmoothConnectionGauge.valueLp_ae 0 1 (AffineConnection.connection c r A)
      (AffineConnection.contDiff_connection c r A hA),
    Lp.coeFn_smul r (AffineBallLp.pull c hr 2 (SmoothConnectionGauge.valueLp c r A hA)),
    AffineBallLp.pull_ae c hr 2 (SmoothConnectionGauge.valueLp c r A hA),
    (AffineBallLp.quasi_forward c hr).ae_eq_comp (SmoothConnectionGauge.valueLp_ae c r A hA)] with y hh hs hp ha
  simp only [Function.comp_apply] at ha
  rw [hh,hs]
  simp only [Pi.smul_apply]
  rw [hp,ha]
  apply PiLp.ext
  intro i
  rfl

theorem curvatureLp_eq :
    SmoothConnectionGauge.curvatureLp 0 1 (AffineConnection.connection c r A)
      (AffineConnection.contDiff_connection c r A hA)=
      r^2 • AffineBallLp.pull c hr 2 (SmoothConnectionGauge.curvatureLp c r A hA) := by
  apply Lp.ext
  filter_upwards [SmoothConnectionGauge.curvatureLp_ae 0 1 (AffineConnection.connection c r A)
      (AffineConnection.contDiff_connection c r A hA),
    Lp.coeFn_smul (r^2) (AffineBallLp.pull c hr 2 (SmoothConnectionGauge.curvatureLp c r A hA)),
    AffineBallLp.pull_ae c hr 2 (SmoothConnectionGauge.curvatureLp c r A hA),
    (AffineBallLp.quasi_forward c hr).ae_eq_comp (SmoothConnectionGauge.curvatureLp_ae c r A hA)] with y hh hs hp ha
  simp only [Function.comp_apply] at ha
  rw [hh,hs]
  simp only [Pi.smul_apply]
  rw [hp,ha]
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  exact AffineConnection.curvature_connection c r A (fun i => (hA i).differentiable (by simp)) y i j

include hr in
theorem norm_curvatureLp :
    ‖SmoothConnectionGauge.curvatureLp 0 1 (AffineConnection.connection c r A)
      (AffineConnection.contDiff_connection c r A hA)‖=‖SmoothConnectionGauge.curvatureLp c r A hA‖ := by
  rw [curvatureLp_eq c hr A hA,norm_smul,Real.norm_of_nonneg (sq_nonneg r),AffineBallLp.norm_pull_two c hr]
  rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ hr.ne',one_pow,one_mul]

end
end YangMillsUniqueness.Gauge.AffinePhysicalData
