import YangMillsUniqueness.Geometry.MatrixFiber
import Mathlib.Algebra.BigOperators.Pi

/-! Finite metric two-form flux algebra. Antisymmetry removes exactly
the half-ordered two-form factor. The proof keeps the actual coefficient
symmetry and uses genuine finite sums, independently of spatial tests. -/

namespace YangMillsUniqueness.Geometry.MetricFluxAlgebra
noncomputable section
open scoped BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1200000
variable {ι V : Type*} [Fintype ι]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def flux (β : ι → ι → ι → ι → ℝ) (F : ι → ι → V) (j l : ι) : V :=
  ∑ z : ι×ι,β z.1 z.2 j l • F z.1 z.2

theorem flux_skew (β : ι → ι → ι → ι → ℝ) (F : ι → ι → V)
    (hβ : ∀ i k j l,β i k j l=β k i l j) (hF : ∀ i k,F i k = -F k i) (j l : ι) :
    flux β F l j = -flux β F j l := by
  calc
    _ = ∑ i,∑ k,β k i l j • F k i := by rw [flux,Fintype.sum_prod_type,Finset.sum_comm]
    _ = ∑ i,∑ k,-(β i k j l • F i k) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      rw [←hβ i k j l,hF k i,smul_neg]
    _ = -flux β F j l := by simp only [flux,Fintype.sum_prod_type,Finset.sum_neg_distrib]

theorem half_alternating (H P : ι → ι → V) (hH : ∀ j l,H j l = -H l j) :
    (1/2 : ℝ)*(∑ j,∑ l,inner ℝ (H j l) (P j l-P l j))=∑ j,∑ l,inner ℝ (H j l) (P j l) := by
  have hs : (∑ j,∑ l,inner ℝ (H j l) (P l j)) = -(∑ j,∑ l,inner ℝ (H j l) (P j l)) := by
    calc
      _ = ∑ j,∑ l,inner ℝ (H l j) (P j l) := Finset.sum_comm
      _ = ∑ j,∑ l,-inner ℝ (H j l) (P j l) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro l _
        rw [hH l j,inner_neg_left]
      _ = _ := by simp only [Finset.sum_neg_distrib]
  simp only [inner_sub_right,Finset.sum_sub_distrib]
  rw [hs]
  ring

theorem interleaved_sum (f : ι → ι → ι → ι → ℝ) :
    (∑ i,∑ j,∑ k,∑ l,f i k j l)=∑ z : ι×ι,∑ w : ι×ι,f z.1 z.2 w.1 w.2 := by
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

theorem contraction (β : ι → ι → ι → ι → ℝ) (F P : ι → ι → V) :
    (∑ z : ι×ι,∑ w : ι×ι,β z.1 z.2 w.1 w.2*inner ℝ (F z.1 z.2) (P w.1 w.2))=
      ∑ w : ι×ι,inner ℝ (flux β F w.1 w.2) (P w.1 w.2) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp only [flux,sum_inner,real_inner_smul_left]

theorem weighted_half (β : ι → ι → ι → ι → ℝ) (F P : ι → ι → V)
    (hβ : ∀ i k j l,β i k j l=β k i l j) (hF : ∀ i k,F i k = -F k i) :
    (1/2 : ℝ)*(∑ i,∑ j,∑ k,∑ l,β i k j l*inner ℝ (F i k) (P j l-P l j))=
      ∑ w : ι×ι,inner ℝ (flux β F w.1 w.2) (P w.1 w.2) := by
  rw [interleaved_sum,contraction β F (fun j l => P j l-P l j)]
  simpa only [Fintype.sum_prod_type] using half_alternating (flux β F) P (fun j l => flux_skew β F hβ hF l j)

end
end YangMillsUniqueness.Geometry.MetricFluxAlgebra
