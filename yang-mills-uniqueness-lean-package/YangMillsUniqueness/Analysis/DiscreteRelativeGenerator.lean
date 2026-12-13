import YangMillsUniqueness.Analysis.DiscreteSobolevField
import YangMillsUniqueness.Spatial.RelativeGaugeStability
import YangMillsUniqueness.Spatial.OrthogonalFirstOrderLimit

/-!
# Actual Sobolev graph fields for the discrete relative generators

Each node contains a chosen small normal Coulomb connection and its
literal weak gauge equation. The relative increments and their spatial
derivatives are constructed. Static relative stability gives the graph
energy bound from the physical time forcing and the existing gauge
increment bound; no generator Sobolev estimate is assumed.
-/

namespace YangMillsUniqueness.DiscreteRelativeGenerator

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter WithLp
open WeakCoulombAlignment WeakSobolevClosed SmallCoulombClosure ClosedGroupLogarithmLp
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ} (G : ClosedMatrixGroup rank)

structure Node (c : Domain) (r : ℝ) where
  gauge : Value (μ := domainMeasure (ball c r)) G
  physical : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))
  connection : Representative (rank := rank) c r
  weak_equation : WeakGradient (ball c r) gauge.val
    (fun x => GaugeGradientBound.firstOrder (gauge.val x) (physical x) (connection.two x))
  lie : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, connection.four x i ∈ G.lie

namespace Node
variable {G}

def orthogonal (P : Node G c r) : OrthogonalCoefficientAction.Value (rank := rank) (μ := domainMeasure (ball c r)) :=
  ⟨P.gauge.val, P.gauge.property.mono fun _ hx => G.orthogonal _ hx⟩

def derivative (P : Node G c r) : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  OrthogonalFirstOrderLimit.firstOrder P.orthogonal P.physical P.connection.two

theorem weak_gradient (P : Node G c r) : WeakGradient (ball c r) P.gauge.val P.derivative :=
  SmoothWeakGradient.weakGradient_congr P.weak_equation (EventuallyEq.refl _ _)
    (OrthogonalFirstOrderLimit.firstOrder_ae P.orthogonal P.physical P.connection.two).symm

theorem derivative_ae (P : Node G c r) : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
    P.derivative x i = P.gauge.val x*P.connection.two x i-P.physical x i*P.gauge.val x := by
  filter_upwards [OrthogonalFirstOrderLimit.firstOrder_ae P.orthogonal P.physical P.connection.two] with x hx
  intro i
  exact congrArg (fun B : CoefficientFiber rank => B i) hx

end Node

def increment (P : ℕ → Node G c r) (j : ℕ) : Ambient (rank := rank) (ball c r) :=
  toLp 2 (RelativeGaugeSobolev.increment G (P j).gauge (P (j+1)).gauge,
    RelativeGaugeSobolev.gradient G (P j).gauge (P (j+1)).gauge (P j).derivative (P (j+1)).derivative)

theorem increment_mem (hr : 0 < r) (P : ℕ → Node G c r) (j : ℕ) : increment G P j ∈ weakGraph (ball c r) :=
  (mem_weakGraph_iff (ball c r) _).mpr
    (RelativeGaugeSobolev.weakGradient_increment G (P j).gauge (P (j+1)).gauge hr
      (P j).derivative (P (j+1)).derivative (P j).weak_gradient (P (j+1)).weak_gradient)

theorem increment_norm_le (hr : 0 < r) (P : ℕ → Node G c r) (j : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hstability : ‖(P (j+1)).gauge.val-(P j).gauge.val‖ ≤ C*‖(P (j+1)).physical-(P j).physical‖)
    (hsmall : (17*(SmoothBallSobolev.smoothConstant : ℝ))*
      (‖(P j).connection.four‖+‖(P (j+1)).connection.four‖) ≤ 1/2) :
    ‖increment G P j‖ ≤ Real.sqrt (C^2+4)*‖(P (j+1)).physical-(P j).physical‖ := by
  have hg := RelativeGaugeStability.norm_gradient_le_physical_difference hr G
    (P j).gauge (P (j+1)).gauge (P j).derivative (P (j+1)).derivative
    (P j).physical (P (j+1)).physical (P j).connection (P (j+1)).connection
    (P j).weak_gradient (P (j+1)).weak_gradient (P j).derivative_ae (P (j+1)).derivative_ae
    (P j).lie (P (j+1)).lie hsmall
  rw [norm_sub_rev (P j).physical] at hg
  have hi : ‖(increment G P j).fst‖ ≤ C*‖(P (j+1)).physical-(P j).physical‖ := by
    change ‖RelativeGaugeSobolev.increment G (P j).gauge (P (j+1)).gauge‖ ≤ _
    rwa [RelativeGaugeSobolev.norm_increment]
  have hG : ‖(increment G P j).snd‖ ≤ 2*‖(P (j+1)).physical-(P j).physical‖ := hg
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2]
  have hi₂ := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr hi
  have hg₂ := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mpr hG
  nlinarith

def field (time : ℕ → ℝ) (P : ℕ → Node G c r) (n : ℕ) :=
  DiscreteSobolevField.field (ball c r) time (increment G P) n

theorem field_weakGradient (hr : 0 < r) (time : ℕ → ℝ) (P : ℕ → Node G c r) (n : ℕ) :
    ∀ᵐ t, WeakGradient (ball c r) (TimeSobolevGraph.value (ball c r) volume (field G time P n) t)
      (TimeSobolevGraph.gradient (ball c r) volume (field G time P n) t) :=
  DiscreteSobolevField.weakGradient (ball c r) time (increment G P) n (fun j _ => increment_mem G hr P j)

theorem energy_le_physical (hr : 0 < r) (time : ℕ → ℝ) (P : ℕ → Node G c r) (n : ℕ)
    (htime : StrictMono time) {C : ℝ} (hC : 0 ≤ C)
    (hstability : ∀ j < n, ‖(P (j+1)).gauge.val-(P j).gauge.val‖ ≤ C*‖(P (j+1)).physical-(P j).physical‖)
    (hsmall : ∀ j < n, (17*(SmoothBallSobolev.smoothConstant : ℝ))*
      (‖(P j).connection.four‖+‖(P (j+1)).connection.four‖) ≤ 1/2)
    (W : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hW : ∀ j < n, MemLp W 2 (volume.restrict (Icc (time j) (time (j+1)))))
    (hinc : ∀ j < n, (P (j+1)).physical-(P j).physical = ∫ t in time j..time (j+1), W t) :
    ‖field G time P n‖^2 ≤ (C^2+4)*(∫ t in time 0..time n, ‖W t‖^2) := by
  have hb (j : ℕ) (hj : j < n) :
      ‖DiscreteSobolevField.nodes (ball c r) (increment G P) (j+1)-
        DiscreteSobolevField.nodes (ball c r) (increment G P) j‖ ≤
        Real.sqrt (C^2+4)*‖(P (j+1)).physical-(P j).physical‖ := by
    rw [DiscreteSobolevField.nodes_succ_sub]
    exact increment_norm_le G hr P j hC (hstability j hj) (hsmall j hj)
  have he := DiscreteGroupLimit.discrete_energy_le_physical_energy
    (Real.sqrt_nonneg (C^2+4)) htime hW hinc hb
  change ‖DiscreteSobolevField.field (ball c r) time (increment G P) n‖^2 ≤ _
  rw [DiscreteSobolevField.field, DiscreteVelocityLimit.velocityLp_norm_sq _ _ _ htime]
  simpa only [Real.sq_sqrt (show 0 ≤ C^2+4 by positivity)] using he

end
end YangMillsUniqueness.DiscreteRelativeGenerator
