import YangMillsUniqueness.Geometry.L2HodgeEnergy

/-! Exact finite cyclic Hilbert-space identities behind two-form Hodge
energy. The ordered derivative, cyclic exterior derivative and column
curl normalizations are kept explicit. -/

namespace YangMillsUniqueness.Geometry.TwoFormHodgeAlgebra
noncomputable section
open scoped BigOperators
set_option maxSynthPendingDepth 2
variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem three_vector (u v w : V) :
    ‖u+v‖^2+‖v+w‖^2+‖w+u‖^2=‖u+v+w‖^2+‖u‖^2+‖v‖^2+‖w‖^2 := by
  simp only [norm_add_sq_real,inner_add_left,real_inner_comm w u]
  ring

theorem sum_cycle (f : ι → ι → ι → ℝ) :
    (∑ i,∑ j,∑ k,f j k i)=∑ i,∑ j,∑ k,f i j k := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

def gradientEnergy (D : ι → ι → ι → V) : ℝ := ∑ i,∑ j,∑ k,‖D i j k‖^2
def pairEnergy (D : ι → ι → ι → V) : ℝ := ∑ i,∑ j,∑ k,‖D i j k+D j k i‖^2
def cyclicEnergy (D : ι → ι → ι → V) : ℝ := ∑ i,∑ j,∑ k,‖D i j k+D j k i+D k i j‖^2

theorem cyclic_energy (D : ι → ι → ι → V) :
    3*pairEnergy D=cyclicEnergy D+3*gradientEnergy D := by
  have h := congrArg (fun f : ι → ι → ι → ℝ => ∑ i,∑ j,∑ k,f i j k)
    (funext fun i => funext fun j => funext fun k => three_vector (D i j k) (D j k i) (D k i j))
  simp only [Finset.sum_add_distrib] at h
  have hp₁ := sum_cycle (fun i j k => ‖D i j k+D j k i‖^2)
  have hp₂ := sum_cycle (fun i j k => ‖D j k i+D k i j‖^2)
  have hx₁ := sum_cycle (fun i j k => ‖D i j k‖^2)
  have hx₂ := sum_cycle (fun i j k => ‖D j k i‖^2)
  rw [hp₂,hp₁,hx₂,hx₁] at h
  change pairEnergy D+pairEnergy D+pairEnergy D=
    cyclicEnergy D+gradientEnergy D+gradientEnergy D+gradientEnergy D at h
  linarith

theorem hodge_of_column_energy (D : ι → ι → ι → V) (Z : ℝ)
    (h : gradientEnergy D=(1/2 : ℝ)*pairEnergy D+Z) :
    gradientEnergy D=(1/3 : ℝ)*cyclicEnergy D+2*Z := by
  have hc := cyclic_energy D
  linarith

end
end YangMillsUniqueness.Geometry.TwoFormHodgeAlgebra
