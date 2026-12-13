import YangMillsUniqueness.Spatial.SmallGaugeBranch

/-!
# The zero connection belongs to the actual small-gauge class

The initial representative is constructed with the identity gauge and
literal zero values, derivatives and curvature. This supplies a real
starting point for the static continuity argument.
-/

namespace YangMillsUniqueness.Spatial.SmallGaugeZero

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment DiscreteRelativeGenerator SmallCoulombClosure
open WeakNormalBallTrace WeakSobolevClosed
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {c : Domain} {r : ℝ}
local notation "μₓ" => domainMeasure (ball c r)

theorem coefficientField_zero :
    coefficientField (fun _ : Fin 4 => (0 : Lp (MatrixFiber rank) 2 μₓ)) =ᵐ[μₓ] 0 := by
  filter_upwards [Lp.coeFn_zero (MatrixFiber rank) 2 μₓ] with x hx
  ext i
  exact hx

def representative : Representative (rank := rank) c r := by
  have hw : WeakGradient (ball c r) (0 : Lp (MatrixFiber rank) 2 μₓ)
      (0 : Lp (CoefficientFiber rank) 2 μₓ) :=
    (mem_weakGraph_iff (ball c r) (0 : Ambient (rank := rank) (ball c r))).mp
      (weakGraph (rank := rank) (ball c r)).zero_mem
  refine ⟨fun _ => 0, fun _ => 0, 0, fun _ => hw,
    (Lp.coeFn_zero (CoefficientFiber rank) 4 μₓ).trans coefficientField_zero.symm, ?_⟩
  intro v D hv hI
  calc
    (∫ x, inner ℝ (coefficientField (fun _ : Fin 4 => (0 : Lp (MatrixFiber rank) 2 μₓ)) x) (D x) ∂μₓ)
        = ∫ x, inner ℝ (0 : CoefficientFiber rank) (D x) ∂μₓ := by
          apply integral_congr_ae
          exact coefficientField_zero.mono fun x hx => by
            change inner ℝ (coefficientField (fun _ : Fin 4 => (0 : Lp (MatrixFiber rank) 2 μₓ)) x) (D x) = _
            rw [hx]
            rfl
    _ = 0 := by simp

@[simp] theorem four_zero : (representative (rank := rank) (c := c) (r := r)).four = 0 := rfl

@[simp] theorem two_zero : (representative (rank := rank) (c := c) (r := r)).two = 0 := by
  simp [Representative.two, representative, CoulombBallSobolev.valueTwo, HilbertArrayLp.assemble_eq_sum]

@[simp] theorem curvature_zero : (representative (rank := rank) (c := c) (r := r)).curvature = 0 := by
  simp [Representative.curvature, representative, HilbertCurvature.curvature,
    HilbertCurvature.curlTensor, WeakNormalBallHodge.curlCoefficient, HilbertArrayLp.assemble_eq_sum]

def gauge (G : ClosedMatrixGroup rank) : ClosedGroupLogarithmLp.Value (μ := μₓ) G :=
  ⟨Lp.const 2 μₓ (1 : MatrixFiber rank), by
    filter_upwards [Lp.coeFn_const 2 μₓ (1 : MatrixFiber rank)] with x hx
    rw [hx]
    exact G.one_mem⟩

theorem gauge_ae (G : ClosedMatrixGroup rank) : (gauge (c := c) (r := r) G).val =ᵐ[μₓ] fun _ => 1 :=
  Lp.coeFn_const 2 μₓ (1 : MatrixFiber rank)

def node (G : ClosedMatrixGroup rank) : Node G c r := by
  refine ⟨gauge G, 0, representative, ?_, ?_⟩
  · apply SmoothWeakGradient.weakGradient_congr
      (SmoothWeakGradient.weakGradient_coordinateGradient
        (contDiff_const : ContDiff ℝ 1 (fun _ : Domain => (1 : MatrixFiber rank))) (ball c r))
      (gauge_ae G).symm
    filter_upwards [Lp.coeFn_zero (CoefficientFiber rank) 2 μₓ] with x hA
    change BallPoincare.coordinateGradient (fun _ : Domain => (1 : MatrixFiber rank)) x =
      GaugeGradientBound.firstOrder ((gauge G).val x) ((0 : Lp (CoefficientFiber rank) 2 μₓ) x)
        ((representative (rank := rank) (c := c) (r := r)).two x)
    rw [two_zero, hA]
    ext i
    simp [SmoothWeakGradient.coordinateGradient_apply, GaugeGradientBound.firstOrder_apply]
  · filter_upwards [Lp.coeFn_zero (CoefficientFiber rank) 4 μₓ] with x hx
    intro i
    change (0 : Lp (CoefficientFiber rank) 4 μₓ) x i ∈ G.lie
    rw [hx]
    exact G.lie.zero_mem

theorem admits_zero (G : ClosedMatrixGroup rank) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    SmallGaugeBranch.Admits G c r ρ 0 0 := by
  refine ⟨node (c := c) (r := r) G, rfl, ?_, ?_⟩
  · change ‖(representative (rank := rank) (c := c) (r := r)).four‖ ≤ ρ
    simpa using hρ
  · change (representative (rank := rank) (c := c) (r := r)).curvature =
      Gauge.TensorCurvatureTransfer.conjugate (node (c := c) (r := r) G).gauge.val
        (0 : Lp (HilbertCurvature.TensorFiber rank) 2 μₓ) (node (c := c) (r := r) G).orthogonal.property
    rw [curvature_zero]
    apply (norm_eq_zero.mp ?_).symm
    rw [Gauge.TensorCurvatureTransfer.norm_conjugate, norm_zero]

end
end YangMillsUniqueness.Spatial.SmallGaugeZero
