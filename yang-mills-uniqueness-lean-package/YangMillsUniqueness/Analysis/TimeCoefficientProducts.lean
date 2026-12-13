import YangMillsUniqueness.Analysis.CoulombEvolutionRHS
import YangMillsUniqueness.Analysis.DoubleLpEmbedding
import YangMillsUniqueness.Analysis.WeakBanachImage

/-!
# Actual coefficient products in time and space

The two matrix multiplication orders are constructed at both exponents:
L2 by L2 gives L1 in time and space, and bounded-in-time spatial L4 by
L2-in-time spatial L4 gives L2. Their representatives agree. Strong L1
product limits therefore identify a bounded weak L2 evolution limit.
-/

namespace YangMillsUniqueness.TimeCoefficientProducts

noncomputable section
open MeasureTheory Geometry Spatial Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
  convert Reuse.LpCommutator.holderTriple_double 2 using 1 <;> norm_num
variable {rank : ℕ} {Ω J : Type*} [MeasurableSpace Ω] [MeasurableSpace J]

def leftFiber : CoefficientFiber rank →L[ℝ] MatrixFiber rank →L[ℝ] CoefficientFiber rank :=
  SmoothMatrixMultiplier.rightCoefficients.flip

def rightFiber : CoefficientFiber rank →L[ℝ] MatrixFiber rank →L[ℝ] CoefficientFiber rank :=
  WeakMatrixProduct.leftCoefficients.flip

@[simp] theorem leftFiber_apply (a : CoefficientFiber rank) (z : MatrixFiber rank) (i : Fin 4) :
    leftFiber a z i = a i*z := SmoothMatrixMultiplier.rightCoefficients_apply z a i

@[simp] theorem rightFiber_apply (a : CoefficientFiber rank) (z : MatrixFiber rank) (i : Fin 4) :
    rightFiber a z i = z*a i := WeakMatrixProduct.leftCoefficients_apply z a i

theorem norm_leftFiber_apply_le (a : CoefficientFiber rank) (z : MatrixFiber rank) :
    ‖leftFiber a z‖ ≤ ‖a‖*‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    (∑ i, ‖leftFiber a z i‖^2) ≤ ∑ i, (‖a i‖*‖z‖)^2 := by
      apply Finset.sum_le_sum
      intro i _
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_mul_le (a i) z)
    _ = _ := by simp only [mul_pow, ← Finset.sum_mul, ← PiLp.norm_sq_eq_of_L2]

theorem norm_rightFiber_apply_le (a : CoefficientFiber rank) (z : MatrixFiber rank) :
    ‖rightFiber a z‖ ≤ ‖a‖*‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    (∑ i, ‖rightFiber a z i‖^2) ≤ ∑ i, (‖z‖*‖a i‖)^2 := by
      apply Finset.sum_le_sum
      intro i _
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_mul_le z (a i))
    _ = _ := by simp only [mul_pow, ← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2]; ring

theorem norm_leftFiber_le : ‖leftFiber (rank := rank)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  simpa only [one_mul] using norm_leftFiber_apply_le a z

theorem norm_rightFiber_le : ‖rightFiber (rank := rank)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  simpa only [one_mul] using norm_rightFiber_apply_le a z

variable (μ : Measure Ω) (ν : Measure J)

def lowLeft : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν →L[ℝ]
    Lp (Lp (MatrixFiber rank) 2 μ) 2 ν →L[ℝ] Lp (Lp (CoefficientFiber rank) 1 μ) 1 ν :=
  (leftFiber (rank := rank) |>.holderL μ 2 2 1).holderL ν 2 2 1

def lowRight : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν →L[ℝ]
    Lp (Lp (MatrixFiber rank) 2 μ) 2 ν →L[ℝ] Lp (Lp (CoefficientFiber rank) 1 μ) 1 ν :=
  (rightFiber (rank := rank) |>.holderL μ 2 2 1).holderL ν 2 2 1

def criticalLeft : Lp (Lp (CoefficientFiber rank) 4 μ) ∞ ν →L[ℝ]
    Lp (Lp (MatrixFiber rank) 4 μ) 2 ν →L[ℝ] Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν :=
  (leftFiber (rank := rank) |>.holderL μ 4 4 2).holderL ν ∞ 2 2

def criticalRight : Lp (Lp (CoefficientFiber rank) 4 μ) ∞ ν →L[ℝ]
    Lp (Lp (MatrixFiber rank) 4 μ) 2 ν →L[ℝ] Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν :=
  (rightFiber (rank := rank) |>.holderL μ 4 4 2).holderL ν ∞ 2 2

theorem criticalLeft_ae (a : Lp (Lp (CoefficientFiber rank) 4 μ) ∞ ν)
    (z : Lp (Lp (MatrixFiber rank) 4 μ) 2 ν) :
    ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, ∀ i, criticalLeft (rank := rank) μ ν a z t x i = a t x i*z t x := by
  filter_upwards [((leftFiber (rank := rank)).holderL μ 4 4 2).coeFn_holder (r := (2 : ℝ≥0∞)) a z] with t ht
  change criticalLeft (rank := rank) μ ν a z t = _ at ht
  rw [ht]
  filter_upwards [(leftFiber (rank := rank)).coeFn_holder (r := (2 : ℝ≥0∞)) (a t) (z t)] with x hx
  intro i
  change ((leftFiber (rank := rank)).holderL μ 4 4 2 (a t) (z t)) x = _ at hx
  rw [hx, leftFiber_apply]

theorem criticalRight_ae (a : Lp (Lp (CoefficientFiber rank) 4 μ) ∞ ν)
    (z : Lp (Lp (MatrixFiber rank) 4 μ) 2 ν) :
    ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, ∀ i, criticalRight (rank := rank) μ ν a z t x i = z t x*a t x i := by
  filter_upwards [((rightFiber (rank := rank)).holderL μ 4 4 2).coeFn_holder (r := (2 : ℝ≥0∞)) a z] with t ht
  change criticalRight (rank := rank) μ ν a z t = _ at ht
  rw [ht]
  filter_upwards [(rightFiber (rank := rank)).coeFn_holder (r := (2 : ℝ≥0∞)) (a t) (z t)] with x hx
  intro i
  change ((rightFiber (rank := rank)).holderL μ 4 4 2 (a t) (z t)) x = _ at hx
  rw [hx, rightFiber_apply]

theorem norm_criticalLeft_le (a : Lp (Lp (CoefficientFiber rank) 4 μ) ∞ ν)
    (z : Lp (Lp (MatrixFiber rank) 4 μ) 2 ν) : ‖criticalLeft (rank := rank) μ ν a z‖ ≤ ‖a‖*‖z‖ := by
  exact ((leftFiber (rank := rank)).holderL μ 4 4 2 |>.norm_holder_apply_apply_le
    (r := (2 : ℝ≥0∞)) a z).trans (by
      have hb := ((leftFiber (rank := rank)).norm_holderL_le (μ := μ) (p := 4) (q := 4) (r := 2)).trans norm_leftFiber_le
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb (norm_nonneg a)) (norm_nonneg z))

theorem norm_criticalRight_le (a : Lp (Lp (CoefficientFiber rank) 4 μ) ∞ ν)
    (z : Lp (Lp (MatrixFiber rank) 4 μ) 2 ν) : ‖criticalRight (rank := rank) μ ν a z‖ ≤ ‖a‖*‖z‖ := by
  exact ((rightFiber (rank := rank)).holderL μ 4 4 2 |>.norm_holder_apply_apply_le
    (r := (2 : ℝ≥0∞)) a z).trans (by
      have hb := ((rightFiber (rank := rank)).norm_holderL_le (μ := μ) (p := 4) (q := 4) (r := 2)).trans norm_rightFiber_le
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb (norm_nonneg a)) (norm_nonneg z))

theorem critical_bracket (a : Lp (Lp (CoefficientFiber rank) 4 μ) ∞ ν)
    (z : Lp (Lp (MatrixFiber rank) 4 μ) 2 ν) :
    criticalLeft (rank := rank) μ ν a z-criticalRight (rank := rank) μ ν a z = CoulombEvolutionRHS.bracket ν a z := by
  apply Lp.ext
  filter_upwards [criticalLeft_ae μ ν a z, criticalRight_ae μ ν a z,
    CoulombEvolutionRHS.bracket_ae ν a z, Lp.coeFn_sub (criticalLeft (rank := rank) μ ν a z) (criticalRight (rank := rank) μ ν a z)] with t hl hr hb hs
  rw [hs, hb]
  change criticalLeft (rank := rank) μ ν a z t-criticalRight (rank := rank) μ ν a z t = _
  apply Lp.ext
  filter_upwards [hl, hr, Lp.coeFn_sub (criticalLeft (rank := rank) μ ν a z t) (criticalRight (rank := rank) μ ν a z t),
    WeakNeumannSolver.bracketL_ae μ (a t) (z t)] with x hlx hrx hsx hbx
  rw [hsx, hbx]
  ext i
  exact (congrArg₂ (·-·) (hlx i) (hrx i)).trans rfl

end
end YangMillsUniqueness.TimeCoefficientProducts
