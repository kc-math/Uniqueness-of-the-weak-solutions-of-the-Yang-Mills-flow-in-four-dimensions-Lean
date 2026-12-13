import YangMillsUniqueness.Analysis.TimeSobolevGraph
import YangMillsUniqueness.Spatial.WeakBallCritical

/-!
# Critical representatives without a mean-zero assumption

Finite relative gauge increments need not have zero mean. The actual
inhomogeneous Sobolev estimate on the ball constructs their measurable
L2-in-time L4-in-space representative from their full weak H1 graph.
-/

namespace YangMillsUniqueness.TimeSobolevInhomogeneous

noncomputable section
open MeasureTheory Geometry Spatial Filter Set Metric
open WeakCoulombAlignment WeakSobolevClosed
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

def four (z : weakGraph (rank := rank) (ball c r)) : Lp (MatrixFiber rank) 4 (domainMeasure (ball c r)) :=
  WeakBallCritical.valueFour c hr z.val.fst z.val.snd ((mem_weakGraph_iff _ _).mp z.property)

theorem four_ae (z : weakGraph (rank := rank) (ball c r)) : four c hr z =ᵐ[domainMeasure (ball c r)] z.val.fst :=
  WeakBallCritical.valueFour_ae c hr _ _ _

theorem norm_four_le (z : weakGraph (rank := rank) (ball c r)) :
    ‖four c hr z‖ ≤ ((SmoothBallSobolev.smoothConstant : ℝ)*(1+2/r))*‖z‖ := by
  have hq : ‖z.val.fst‖ ≤ ‖z‖ := WithLp.norm_fst_le (p := 2)
    (α := Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (β := Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) z.val
  have hD : ‖z.val.snd‖ ≤ ‖z‖ := WithLp.norm_snd_le (p := 2)
    (α := Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (β := Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) z.val
  calc
    _ ≤ (SmoothBallSobolev.smoothConstant : ℝ)*(‖z.val.snd‖+(2/r)*‖z.val.fst‖) :=
      WeakBallCritical.norm_valueFour_le c hr _ _ _
    _ ≤ (SmoothBallSobolev.smoothConstant : ℝ)*(‖z‖+(2/r)*‖z‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hD (mul_le_mul_of_nonneg_left hq (by positivity)))
        SmoothBallSobolev.smoothConstant.coe_nonneg
    _ = _ := by ring

def fourLinear : weakGraph (rank := rank) (ball c r) →ₗ[ℝ]
    Lp (MatrixFiber rank) 4 (domainMeasure (ball c r)) where
  toFun := four c hr
  map_add' z w := by
    apply Lp.ext
    filter_upwards [four_ae c hr (z+w), four_ae c hr z, four_ae c hr w,
      Lp.coeFn_add z.val.fst w.val.fst, Lp.coeFn_add (four c hr z) (four c hr w)] with x ha hz hw hv ho
    change four c hr (z+w) x = _
    rw [ha, ho]
    change (z.val.fst+w.val.fst) x = four c hr z x+four c hr w x
    rw [hv]
    change z.val.fst x+w.val.fst x = _
    rw [hz, hw]
  map_smul' a z := by
    apply Lp.ext
    filter_upwards [four_ae c hr (a • z), four_ae c hr z,
      Lp.coeFn_smul a z.val.fst, Lp.coeFn_smul a (four c hr z)] with x ha hz hv ho
    change four c hr (a • z) x = _
    rw [ha]
    change (a • z.val.fst) x = (a • four c hr z) x
    rw [hv, ho]
    change a • z.val.fst x = a • four c hr z x
    rw [hz]

def fourL : weakGraph (rank := rank) (ball c r) →L[ℝ]
    Lp (MatrixFiber rank) 4 (domainMeasure (ball c r)) :=
  (fourLinear c hr).mkContinuous ((SmoothBallSobolev.smoothConstant : ℝ)*(1+2/r)) (norm_four_le c hr)

variable {J : Type*} [MeasurableSpace J] (ν : Measure J)

include hr in
theorem exists_four
    (q : Lp (Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) 2 ν)
    (D : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) 2 ν)
    (hw : ∀ᵐ t ∂ν, WeakGradient (ball c r) (q t) (D t)) :
    ∃ q₄ : Lp (Lp (MatrixFiber rank) 4 (domainMeasure (ball c r))) 2 ν,
      (∀ᵐ t ∂ν, q₄ t =ᵐ[domainMeasure (ball c r)] q t) ∧
      ‖q₄‖ ≤ ((SmoothBallSobolev.smoothConstant : ℝ)*(1+2/r))*(‖q‖+‖D‖) := by
  let U := ball c r
  let Z := TimeSobolevGraph.pair U ν q D
  let K := weakGraph (rank := rank) U
  letI : CompleteSpace K := (weakGraph_isClosed U).completeSpace_coe
  have hK := TimeSobolevGraph.pair_mem_weakGraph U ν q D hw
  let z := L2ClosedSubmodule.retract ν K Z
  let q₄ := (fourL (rank := rank) c hr).compLpL 2 ν z
  have hz : ∀ᵐ t ∂ν, (z t).val = WithLp.toLp 2 (q t, D t) := by
    filter_upwards [L2ClosedSubmodule.retract_ae ν K Z hK, TimeSobolevGraph.pair_ae U ν q D] with t ht hp
    exact ht.trans hp
  have hc : 0 ≤ (SmoothBallSobolev.smoothConstant : ℝ)*(1+2/r) :=
    mul_nonneg SmoothBallSobolev.smoothConstant.coe_nonneg (by positivity)
  have ha : ∀ᵐ t ∂ν, q₄ t =ᵐ[domainMeasure U] q t ∧
      ‖q₄ t‖ ≤ ((SmoothBallSobolev.smoothConstant : ℝ)*(1+2/r))*‖Z t‖ := by
    filter_upwards [(fourL (rank := rank) c hr).coeFn_compLpL (p := 2) (μ := ν) z,
      hz, L2ClosedSubmodule.retract_ae ν K Z hK] with t ht hzt hZZ
    change q₄ t = four c hr (z t) at ht
    rw [ht]
    refine ⟨?_, ?_⟩
    · simpa only [hzt, WithLp.toLp_fst] using four_ae c hr (z t)
    · have hn : ‖z t‖ = ‖Z t‖ := by
        change ‖(z t).val‖ = ‖Z t‖
        exact congrArg norm hZZ
      exact (norm_four_le c hr (z t)).trans_eq (congrArg
        (fun s => ((SmoothBallSobolev.smoothConstant : ℝ)*(1+2/r))*s) hn)
  refine ⟨q₄, ha.mono fun _ ht => ht.1, ?_⟩
  have hb : ‖Z‖ ≤ ‖q‖+‖D‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have he := TimeSobolevGraph.norm_pair_sq U ν q D
    change ‖Z‖^2 = _ at he
    nlinarith [mul_nonneg (norm_nonneg q) (norm_nonneg D)]
  exact (Lp.norm_le_mul_norm_of_ae_le_mul (ha.mono fun _ ht => ht.2)).trans
    (mul_le_mul_of_nonneg_left hb hc)

end
end YangMillsUniqueness.TimeSobolevInhomogeneous
