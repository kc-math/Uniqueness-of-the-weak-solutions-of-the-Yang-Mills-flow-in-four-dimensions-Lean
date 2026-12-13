import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Small-coefficient absorption

Real inequalities used in the corrected Coulomb estimates and in (4.57)-(4.60).
These results prove only the algebraic consequences of their explicit hypotheses.
-/

namespace YangMillsUniqueness

/-- A nonnegative quantity cannot be bounded by a strict contraction of itself. -/
theorem eq_zero_of_le_small_mul {x c : ℝ}
    (hx : 0 ≤ x) (hc : c < 1) (h : x ≤ c * x) : x = 0 := by
  nlinarith

/-- Absorption with a convenient factor two; no sign assumption on `c` is needed. -/
theorem absorb_half {x y c : ℝ}
    (hx : 0 ≤ x) (hc : c ≤ 1 / 2) (h : x ≤ y + c * x) : x ≤ 2 * y := by
  nlinarith

/-- Corrected Lemma 2.5: the critical connection norm is retained in the premise. -/
theorem small_connection_bound {connection curvature C δ : ℝ}
    (hconnection : 0 ≤ connection)
    (hsmall : C * δ ≤ 1 / 2)
    (helliptic : connection ≤ C * curvature + C * δ * connection) :
    connection ≤ 2 * C * curvature := by
  have h := absorb_half hconnection hsmall helliptic
  nlinarith

/-- The energy estimate used to show an initial Coulomb transition is constant. -/
theorem initial_transition_energy_zero {energy C a₁ a₂ : ℝ}
    (henergy : 0 ≤ energy) (hsmall : C * (a₁ + a₂) < 1)
    (hestimate : energy ≤ C * (a₁ + a₂) * energy) : energy = 0 :=
  eq_zero_of_le_small_mul henergy hsmall hestimate

/-- First absorb the weighted overlap contribution in (4.57). -/
theorem overlap_absorption {Z Y I c₁ c₂ c₃ L : ℝ}
    (hZ : 0 ≤ Z) (hsmall : c₃ * L ≤ 1 / 2)
    (h : Z ≤ c₁ * Y + c₂ * I + c₃ * L * Z) :
    Z ≤ 2 * c₁ * Y + 2 * c₂ * I := by
  have ha := absorb_half hZ hsmall h
  nlinarith

/-- Close both coupled estimates with explicit smallness constants.

`X` is the cutoff curvature energy, `Y` the accumulated cutoff dissipation,
`Z` the accumulated temporal-component energy, and `I = ∫ h E`.
-/
theorem coupled_energy_absorption {X Y Z I A B ε c₁ c₂ c₃ L : ℝ}
    (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hBε : 0 ≤ B * ε)
    (hsmallL : c₃ * L ≤ 1 / 2) (hsmallε : 2 * B * ε * c₁ ≤ 1 / 2)
    (hinterior : X + Y ≤ A * I + B * ε * Z)
    (hoverlap : Z ≤ c₁ * Y + c₂ * I + c₃ * L * Z) :
    X + Y / 2 ≤ (A + 2 * B * ε * c₂) * I := by
  have hZbound := overlap_absorption hZ hsmallL hoverlap
  have hmul := mul_le_mul_of_nonneg_left hZbound hBε
  have hYsmall := mul_le_mul_of_nonneg_right hsmallε hY
  nlinarith

/-- Recover the temporal energy after the interior estimate has closed. -/
theorem temporal_energy_bound {Z Y I M c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hY : Y ≤ M * I)
    (hZ : Z ≤ 2 * c₁ * Y + 2 * c₂ * I) :
    Z ≤ (2 * c₁ * M + 2 * c₂) * I := by
  have hmul := mul_le_mul_of_nonneg_left hY (show (0 : ℝ) ≤ 2 * c₁ by positivity)
  nlinarith

end YangMillsUniqueness
