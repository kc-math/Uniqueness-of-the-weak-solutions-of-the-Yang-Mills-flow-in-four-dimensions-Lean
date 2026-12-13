import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.Basic

/-! Quantitative comparison between a coordinate graph and its actual
bounded lower-order perturbation. The connection-value term is retained. -/

namespace YangMillsUniqueness.Geometry.SobolevGraphEnergy
open scoped Topology
set_option maxHeartbeats 1500000

def graphFactor (B : ℝ) : ℝ := 2 + 2 * B ^ 2
theorem graphFactor_pos (B : ℝ) : 0 < graphFactor B := by unfold graphFactor; positivity

theorem graph_sq_le {a b c B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hcb : c ≤ b + B * a) : a ^ 2 + c ^ 2 ≤ graphFactor B * (a ^ 2 + b ^ 2) := by
  have hsq := (sq_le_sq₀ hc (add_nonneg hb (mul_nonneg hB ha))).mpr hcb
  have hcross := sq_nonneg (b - B * a)
  have hrest : 0 ≤ B ^ 2 * b ^ 2 := mul_nonneg (sq_nonneg B) (sq_nonneg b)
  unfold graphFactor
  nlinarith [sq_nonneg a, sq_nonneg b]

theorem intrinsic_graph_bounds {a b c B L₁ L₂ C₁ C₂ E₁ E₂ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hcb : c ≤ b + B * a) (hbc : b ≤ c + B * a)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hC : 0 ≤ max C₁ C₂)
    (he₁ : L₁ * a ^ 2 ≤ E₁ ∧ E₁ ≤ C₁ * a ^ 2)
    (he₂ : L₂ * c ^ 2 ≤ E₂ ∧ E₂ ≤ C₂ * c ^ 2) :
    (min L₁ L₂ / graphFactor B) * (a ^ 2 + b ^ 2) ≤ E₁ + E₂ ∧
      E₁ + E₂ ≤ (max C₁ C₂ * graphFactor B) * (a ^ 2 + b ^ 2) := by
  have hL : 0 < min L₁ L₂ := lt_min hL₁ hL₂
  have hlo : min L₁ L₂ * (a ^ 2 + c ^ 2) ≤ E₁ + E₂ := by
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left L₁ L₂) (sq_nonneg a),
      mul_le_mul_of_nonneg_right (min_le_right L₁ L₂) (sq_nonneg c)]
  have hhi : E₁ + E₂ ≤ max C₁ C₂ * (a ^ 2 + c ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (sq_nonneg a),
      mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (sq_nonneg c)]
  constructor
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (graphFactor_pos B)).mpr
    calc
      _ ≤ min L₁ L₂ * (graphFactor B * (a ^ 2 + c ^ 2)) :=
        mul_le_mul_of_nonneg_left (graph_sq_le ha hc hb hB hbc) hL.le
      _ ≤ (E₁ + E₂) * graphFactor B := by nlinarith [mul_le_mul_of_nonneg_left hlo (graphFactor_pos B).le]
  · exact hhi.trans ((mul_le_mul_of_nonneg_left (graph_sq_le ha hb hc hB hcb) hC).trans_eq (by ring))

end YangMillsUniqueness.Geometry.SobolevGraphEnergy
