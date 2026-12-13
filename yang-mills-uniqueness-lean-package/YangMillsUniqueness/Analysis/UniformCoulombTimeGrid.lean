import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Explicit uniform time grids with vanishing mesh

The m-th grid has m+1 intervals. Its formula is defined at every natural
index and is strictly increasing when T>0, including beyond the terminal
index. Sampling a path beyond that index can therefore use its already
constructed endpoint clamp.
-/

namespace YangMillsUniqueness.UniformCoulombTimeGrid
noncomputable section
open Filter Set
open scoped Topology

def count (m : ℕ) : ℕ := m+1
def time (T : ℝ) (m j : ℕ) : ℝ := T*(j : ℝ)/((m : ℝ)+1)
def mesh (T : ℝ) (m : ℕ) : ℝ := T/((m : ℝ)+1)

theorem count_pos (m : ℕ) : 0 < count m := Nat.succ_pos m

theorem strict {T : ℝ} (hT : 0 < T) (m : ℕ) : StrictMono (time T m) := by
  intro i j hij
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (by exact_mod_cast hij) hT) (by positivity)

@[simp] theorem start (T : ℝ) (m : ℕ) : time T m 0=0 := by simp [time]

@[simp] theorem finish (T : ℝ) (m : ℕ) : time T m (count m)=T := by
  have hd : (m : ℝ)+1 ≠ 0 := by positivity
  simp only [time,count,Nat.cast_add,Nat.cast_one]
  exact mul_div_cancel_right₀ T hd

theorem step (T : ℝ) (m j : ℕ) : time T m (j+1)-time T m j=mesh T m := by
  simp only [time,mesh,Nat.cast_add,Nat.cast_one]
  ring

theorem mesh_bound (T : ℝ) (m j : ℕ) (_hj : j < count m) :
    time T m (j+1)-time T m j ≤ mesh T m := (step T m j).le

theorem mesh_pos {T : ℝ} (hT : 0 < T) (m : ℕ) : 0 < mesh T m := by
  unfold mesh
  positivity

theorem mesh_zero (T : ℝ) : Tendsto (mesh T) atTop (𝓝 0) := by
  unfold mesh
  simpa only [div_eq_mul_inv,one_div,one_mul,mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul T

theorem time_mem {T : ℝ} (hT : 0 < T) (m j : ℕ) (hj : j ≤ count m) :
    time T m j ∈ Icc (0 : ℝ) T := by
  have hl := (strict hT m).monotone (Nat.zero_le j)
  have hr := (strict hT m).monotone hj
  simpa only [mem_Icc,start,finish] using And.intro hl hr

end
end YangMillsUniqueness.UniformCoulombTimeGrid
