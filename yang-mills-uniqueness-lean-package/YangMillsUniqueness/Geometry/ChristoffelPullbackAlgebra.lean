import YangMillsUniqueness.Geometry.ChristoffelLowering

/-!
# Recovering the Christoffel coordinate law from lowered Koszul data

All metric lowering and Jacobian inverses here are actual finite matrix
operations. The algebraic inputs are proved from genuine metric and
chart derivatives in the subsequent geometric instantiation.
-/

namespace YangMillsUniqueness.Geometry.ChristoffelPullbackAlgebra
noncomputable section
open ChristoffelKoszulAlgebra
open scoped BigOperators
set_option maxHeartbeats 2500000

def correction (J : Matrix I I ℝ) (H C : Three) (i j : I) : I → ℝ :=
  (fun a => H i j a) + ∑ b : I, ∑ c : I, (J i b * J j c) • (fun a => C a b c)

@[simp] theorem correction_apply (J : Matrix I I ℝ) (H C : Three) (i j a : I) :
    correction J H C i j a = H i j a + ∑ b : I, ∑ c : I, J i b * J j c * C a b c := by
  simp only [correction, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem lower_hessian (G J : Matrix I I ℝ) (hG : ∀ a b, G a b = G b a) (H : Three) (i j k : I) :
    J.mulVec (G.mulVec (fun a => H i j a)) k =
      ∑ a : I, ∑ b : I, H i j a * J k b * G a b := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [hG b a]
  ring

theorem lower_correction (G J : Matrix I I ℝ) (hG : ∀ a b, G a b = G b a) (H D C : Three)
    (hC : ∀ i j, G.mulVec (fun a => C a i j) = fun k => koszul D i j k) (i j k : I) :
    J.mulVec (G.mulVec (correction J H C i j)) k =
      (∑ a : I, ∑ b : I, H i j a * J k b * G a b) +
        ∑ a : I, ∑ b : I, ∑ c : I, J i a * J j b * J k c * koszul D a b c := by
  let L := J.mulVecLin.comp G.mulVecLin
  have hexp : J.mulVec (G.mulVec (correction J H C i j)) k =
      J.mulVec (G.mulVec (fun a => H i j a)) k +
        ∑ a : I, ∑ b : I, (J i a * J j b) * J.mulVec (G.mulVec (fun c => C c a b)) k := by
    change L ((fun a => H i j a) + ∑ a : I, ∑ b : I, (J i a * J j b) • (fun c => C c a b)) k = _
    simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  rw [hexp, lower_hessian G J hG H i j k]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [hC a b]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem coordinate_law (G P J : Matrix I I ℝ) (hG : ∀ a b, G a b = G b a)
    (hGi : IsUnit G) (hJi : IsUnit J) (hP : P = J * G * J.transpose)
    (H D E C B : Three) (hH : ∀ i j a, H i j a = H j i a)
    (hE : E = fun a b c => hPart G J H a b c + chainPart J D a b c)
    (hC : ∀ i j, G.mulVec (fun a => C a i j) = fun k => koszul D i j k)
    (hB : ∀ i j, P.mulVec (fun a => B a i j) = fun k => koszul E i j k) (i j : I) :
    J.transpose.mulVec (fun a => B a i j) = correction J H C i j := by
  apply (Matrix.mulVec_injective_iff_isUnit.mpr hGi)
  apply (Matrix.mulVec_injective_iff_isUnit.mpr hJi)
  calc
    J.mulVec (G.mulVec (J.transpose.mulVec (fun a => B a i j))) = P.mulVec (fun a => B a i j) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hP]
    _ = fun k => koszul E i j k := hB i j
    _ = J.mulVec (G.mulVec (correction J H C i j)) := by
      funext k
      rw [hE, koszul_pullback G J H D hH]
      exact (lower_correction G J hG H D C hC i j k).symm

end
end YangMillsUniqueness.Geometry.ChristoffelPullbackAlgebra
