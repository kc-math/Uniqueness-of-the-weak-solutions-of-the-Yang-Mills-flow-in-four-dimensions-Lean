import YangMillsUniqueness.Analysis.TimeSobolevGraph
import YangMillsUniqueness.Spatial.SmoothBallSobolev

/-!
# Actual critical L2-in-time L4-in-space representatives

The actual mean-zero weak spatial graph and its proved critical Sobolev
embedding construct a measurable Bochner L2 critical representative.
No critical representative, critical norm or measurability choice is
assumed. Orthogonal projection lifts the same graph field to its closed
subspace and the bounded linear embedding supplies the time-space class.
-/

namespace YangMillsUniqueness.TimeSobolevCritical

noncomputable section
open MeasureTheory Geometry Spatial Filter Set Metric
open WeakCoulombAlignment WeakSobolevClosed WeakSobolevNeumann
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (c : Domain) {r : ℝ}

theorem norm_two_le (hr : 0 < r)
    (q : Lp (Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) 2 ν)
    (D : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) 2 ν)
    (hw : ∀ᵐ t ∂ν, WeakGradient (ball c r) (q t) (D t))
    (hm : ∀ᵐ t ∂ν, (∫ x, q t x ∂domainMeasure (ball c r)) = 0) : ‖q‖ ≤ (8*r)*‖D‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hw, hm] with t ht hmean
  exact WeakBallPoincare.meanZeroPoincare_ball c hr (q t) (D t) ht hmean

theorem exists_four (hr : 0 < r)
    (q : Lp (Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) 2 ν)
    (D : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) 2 ν)
    (hw : ∀ᵐ t ∂ν, WeakGradient (ball c r) (q t) (D t))
    (hm : ∀ᵐ t ∂ν, (∫ x, q t x ∂domainMeasure (ball c r)) = 0) :
    ∃ q₄ : Lp (Lp (MatrixFiber rank) 4 (domainMeasure (ball c r))) 2 ν,
      (∀ᵐ t ∂ν, q₄ t =ᵐ[domainMeasure (ball c r)] q t) ∧
      ‖q₄‖ ≤ (17*(SmoothBallSobolev.smoothConstant : ℝ))*‖D‖ := by
  let U := ball c r
  let Z := TimeSobolevGraph.pair U ν q D
  let K := meanZeroGraph (rank := rank) U
  letI : CompleteSpace K := (meanZeroGraph_isClosed (rank := rank) U).completeSpace_coe
  have hK : ∀ᵐ t ∂ν, Z t ∈ K := by
    filter_upwards [TimeSobolevGraph.pair_ae U ν q D, hw, hm] with t hp ht hmean
    change TimeSobolevGraph.pair U ν q D t ∈ meanZeroGraph U
    rw [hp]
    exact (mem_meanZeroGraph_iff U _).mpr ⟨ht, hmean⟩
  let z : Lp (MeanZeroSpace (rank := rank) U) 2 ν := L2ClosedSubmodule.retract ν K Z
  have hz : ∀ᵐ t ∂ν, (z t).val = WithLp.toLp 2 (q t, D t) := by
    filter_upwards [L2ClosedSubmodule.retract_ae ν K Z hK, TimeSobolevGraph.pair_ae U ν q D] with t ht hp
    exact ht.trans hp
  let hPS := SmoothBallSobolev.strongCriticalBound_ball rank c hr
  let hC : 0 ≤ 17*(SmoothBallSobolev.smoothConstant : ℝ) := mul_nonneg (by norm_num) SmoothBallSobolev.smoothConstant.coe_nonneg
  let L := valueL4L U hPS hC
  let q₄ := L.compLpL 2 ν z
  have ha : ∀ᵐ t ∂ν, q₄ t =ᵐ[domainMeasure U] q t ∧
      ‖q₄ t‖ ≤ (17*(SmoothBallSobolev.smoothConstant : ℝ))*‖D t‖ := by
    filter_upwards [L.coeFn_compLpL (p := 2) (μ := ν) z, hz] with t ht hzt
    have hv : value U (z t) = q t := congrArg (fun v : Ambient (rank := rank) U => v.fst) hzt
    have hd : WeakSobolevClosed.gradient U (z t) = D t := congrArg (fun v : Ambient (rank := rank) U => v.snd) hzt
    change q₄ t = L (z t) at ht
    have he : q₄ t = valueL4 U hPS (z t) := ht
    refine ⟨?_, ?_⟩
    · rw [he]
      simpa only [hv] using valueL4_ae U hPS (z t)
    · rw [he]
      simpa only [hd] using norm_valueL4_le U hPS (z t)
  refine ⟨q₄, ha.mono fun _ ht => ht.1, ?_⟩
  exact Lp.norm_le_mul_norm_of_ae_le_mul (ha.mono fun _ ht => ht.2)

end
end YangMillsUniqueness.TimeSobolevCritical
