import YangMillsUniqueness.Geometry.MetricChristoffelCurvature
import Mathlib.Tactic

/-!
# Finite Koszul algebra for an actual coordinate change

The differentiated pullback metric splits into a symmetric Hessian term
and the three-Jacobian pullback of the old metric derivative. Polarizing
these terms gives the lowered connection transformation law. No inverse
metric or coordinate transformation law is assumed here.
-/

namespace YangMillsUniqueness.Geometry.ChristoffelKoszulAlgebra
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 2000000
abbrev I := Fin 4
abbrev Two := I → I → ℝ
abbrev Three := I → I → I → ℝ

def koszul (D : Three) (i j k : I) : ℝ := (D i j k + D j i k - D k i j) / 2
def hPart (G J : Two) (H : Three) (k i j : I) : ℝ :=
  (∑ a : I, ∑ b : I, H i k a * J j b * G a b) +
    (∑ a : I, ∑ b : I, H j k a * J i b * G a b)
def chainPart (J : Two) (D : Three) (k i j : I) : ℝ :=
  ∑ a : I, ∑ b : I, ∑ c : I, J k a * J i b * J j c * D a b c

theorem koszul_add (D E : Three) (i j k : I) :
    koszul (fun a b c => D a b c + E a b c) i j k = koszul D i j k + koszul E i j k := by
  unfold koszul
  ring

theorem koszul_hPart (G J : Two) (H : Three) (hH : ∀ i j a, H i j a = H j i a) (i j k : I) :
    koszul (hPart G J H) i j k = ∑ a : I, ∑ b : I, H i j a * J k b * G a b := by
  have h1 : (∑ a : I, ∑ b : I, H j i a * J k b * G a b) = ∑ a : I, ∑ b : I, H i j a * J k b * G a b := by
    simp_rw [hH j i]
  have h2 : (∑ a : I, ∑ b : I, H k i a * J j b * G a b) = ∑ a : I, ∑ b : I, H i k a * J j b * G a b := by
    simp_rw [hH k i]
  have h3 : (∑ a : I, ∑ b : I, H k j a * J i b * G a b) = ∑ a : I, ∑ b : I, H j k a * J i b * G a b := by
    simp_rw [hH k j]
  unfold koszul hPart
  rw [h1, h2, h3]
  ring

theorem chain_swap (J : Two) (D : Three) (i j k : I) :
    chainPart J D j i k = ∑ a : I, ∑ b : I, ∑ c : I, J i a * J j b * J k c * D b a c := by
  unfold chainPart
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem chain_rotate (J : Two) (D : Three) (i j k : I) :
    chainPart J D k i j = ∑ a : I, ∑ b : I, ∑ c : I, J i a * J j b * J k c * D c a b := by
  unfold chainPart
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem koszul_chainPart (J : Two) (D : Three) (i j k : I) :
    koszul (chainPart J D) i j k =
      ∑ a : I, ∑ b : I, ∑ c : I, J i a * J j b * J k c * koszul D a b c := by
  rw [koszul, chain_swap J D i j k, chain_rotate J D i j k]
  unfold chainPart
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  unfold koszul
  ring

theorem koszul_pullback (G J : Two) (H D : Three) (hH : ∀ i j a, H i j a = H j i a) (i j k : I) :
    koszul (fun a b c => hPart G J H a b c + chainPart J D a b c) i j k =
      (∑ a : I, ∑ b : I, H i j a * J k b * G a b) +
        ∑ a : I, ∑ b : I, ∑ c : I, J i a * J j b * J k c * koszul D a b c := by
  rw [koszul_add, koszul_hPart G J H hH, koszul_chainPart]

end
end YangMillsUniqueness.Geometry.ChristoffelKoszulAlgebra
