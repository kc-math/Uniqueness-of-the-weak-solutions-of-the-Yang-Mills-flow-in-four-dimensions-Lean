import YangMillsUniqueness.Gauge.AffinePhysicalData
import YangMillsUniqueness.Gauge.AffineBallGaugeNode
import YangMillsUniqueness.Gauge.SmallCurvatureCoulombBall

/-!
# Radius-uniform smooth small-curvature gauge existence on arbitrary balls

The constants are the proved unit-ball constants and depend on matrix
rank alone. Actual affine connection/curvature classes transfer the
physical data to the unit ball. The constructed weak node transfers back
with its identical critical L4 norm. Its genuine curvature covariance is
derived from actual physical H1 data, not assumed during transport.
-/

namespace YangMillsUniqueness.Gauge.UniformSmoothCoulombBall
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment CoulombBallSobolev
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

def rho (rank : ℕ) : ℝ := SmoothSmallCoulombExistence.rho (rank := rank) (r := 1) (by norm_num)
def epsilon (rank : ℕ) : ℝ := SmoothSmallCoulombExistence.epsilon (rank := rank) (r := 1) (by norm_num)

theorem rho_pos (rank : ℕ) : 0<rho rank := SmoothSmallCoulombExistence.rho_pos (rank := rank) (r := 1) (by norm_num)
theorem epsilon_pos (rank : ℕ) : 0<epsilon rank := SmoothSmallCoulombExistence.epsilon_pos (rank := rank) (r := 1) (by norm_num)
theorem absorption (rank : ℕ) : 8*criticalConstant*rho rank≤1 :=
  SmallCurvatureCoulombBall.absorption_threshold (rank := rank) (r := 1) (by norm_num)

theorem admits {rank : ℕ} (G : ClosedMatrixGroup rank) (c : Domain) {r : ℝ} (hr : 0<r)
    (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (hLie : ∀ x i, A x i ∈ G.lie) (hF : ‖SmoothConnectionGauge.curvatureLp c r A hA‖<epsilon rank) :
    SmallGaugeBranch.Admits G c r (rho rank) (SmoothConnectionGauge.valueLp c r A hA)
      (SmoothConnectionGauge.curvatureLp c r A hA) := by
  let Ah := AffineConnection.connection c r A
  have hh := AffineConnection.contDiff_connection c r A hA
  have hunitF : ‖SmoothConnectionGauge.curvatureLp 0 1 Ah hh‖≤
      CoulombRepresentativeStrictMargin.curvatureThreshold (rho rank) := by
    rw [AffinePhysicalData.norm_curvatureLp c hr A hA]
    exact hF.le
  have hu := SmoothSmallCoulombExistence.admits G (r := 1) (by norm_num) (rho rank) (rho_pos rank)
    le_rfl Ah hh (AffineConnection.connection_mem_lie G c r A hLie) hunitF
  obtain ⟨Pu,hphysical,hsmall,_hcurvature⟩ := hu
  have hPu : Pu.physical=r • AffineBallLp.pull c hr 2 (SmoothConnectionGauge.valueLp c r A hA) :=
    hphysical.trans (AffinePhysicalData.valueLp_eq c hr A hA)
  let P := AffineBallGaugeNode.node c hr G (SmoothConnectionGauge.valueLp c r A hA) Pu hPu
  have hsmallP : ‖P.connection.four‖≤rho rank :=
    (AffineBallGaugeNode.node_four_norm c hr G Pu (SmoothConnectionGauge.valueLp c r A hA) hPu).trans_le hsmall
  let q := SmoothH1ConnectionData.values (r := r) c A (fun i => (hA i).of_le (by simp))
  let D := SmoothH1ConnectionData.gradient (r := r) c A (fun i => (hA i).of_le (by simp))
  have hw := SmoothH1ConnectionData.weak_gradient (r := r) c A (fun i => (hA i).of_le (by simp))
  have hvalue : WeakConnectionSobolev.valueTwo q=SmoothConnectionGauge.valueLp c r A hA :=
    SmoothH1ConnectionData.valueTwo_eq c A hA
  have he : (GaugeNodeAssembly.ofNode P).gauged (WeakConnectionSobolev.valueTwo q)=P.connection.two := by
    rw [hvalue]
    exact GaugeNodeAssembly.ofNode_gauged P
  have hcov := GaugeNodeAssembly.curvature_eq hr (GaugeNodeAssembly.ofNode P) q D hw P.connection he
  rw [show WeakConnectionSobolev.curvature c hr q D hw=SmoothConnectionGauge.curvatureLp c r A hA from
    SmoothH1ConnectionData.curvature_eq c hr A hA] at hcov
  exact ⟨P,rfl,hsmallP,hcov⟩

theorem smoothExistence {rank : ℕ} (G : ClosedMatrixGroup rank) (c : Domain) {r : ℝ} (hr : 0<r) :
    SmallGaugeDensity.SmoothExistence G c r (rho rank) (epsilon rank) := by
  intro A hA hLie hF
  exact admits G c hr A hA hLie hF

end
end YangMillsUniqueness.Gauge.UniformSmoothCoulombBall
