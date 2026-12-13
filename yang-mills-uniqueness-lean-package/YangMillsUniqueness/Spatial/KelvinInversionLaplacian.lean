import YangMillsUniqueness.Spatial.KelvinInversionCoordinates

/-!
# The actual four-dimensional Kelvin composition Laplacian

Both chain rules are proved for the literal inversion. The orthogonality
of its genuine first jet and the trace of its genuine second jet give
the Laplacian formula, including the first-order drift term in dimension
four.
-/

namespace YangMillsUniqueness.Spatial.KelvinInversionLaplacian
noncomputable section
open Geometry Set Filter
open WeakCoulombAlignment FourDimensionalNewtonKernel KelvinInversionCalculus KelvinInversionCoordinates
open NewtonFundamentalSolutionDistribution (derivative laplacian smooth_derivative)
open scoped Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000

theorem derivative_mul {f g : Domain → ℝ} {x : Domain}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 4) :
    testDerivative (fun y => f y*g y) x j = testDerivative f x j*g x + f x*testDerivative g x j := by
  have h := hf.hasFDerivAt.mul hg.hasFDerivAt
  change HasFDerivAt (fun y => f y*g y) _ x at h
  rw [testDerivative,h.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,testDerivative]
  ring

theorem derivative_sum (f : Fin 4 → Domain → ℝ) {x : Domain}
    (hf : ∀ k, DifferentiableAt ℝ (f k) x) (j : Fin 4) :
    testDerivative (fun y => ∑ k : Fin 4, f k y) x j = ∑ k : Fin 4, testDerivative (f k) x j := by
  rw [testDerivative,fderiv_fun_sum (fun k _ => hf k),sum_apply]
  rfl

theorem second_comp {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    {x : Domain} (hx : x ≠ 0) (i j : Fin 4) :
    testDerivative (fun y => testDerivative (u ∘ inversion) y i) x j =
      (∑ k : Fin 4, second k i j x*derivative u k (inversion x)) +
      ∑ k : Fin 4, ∑ l : Fin 4,
        jacobian k i x*jacobian l j x*testDerivative (derivative u k) (inversion x) l := by
  let v : Fin 4 → Domain → ℝ := fun k => derivative u k ∘ inversion
  have hI := (hasFDerivAt_inversion hx).differentiableAt
  have hv (k : Fin 4) : DifferentiableAt ℝ (v k) x :=
    ((smooth_derivative hu k).differentiable (by simp) (inversion x)).comp x hI
  have he : (fun y => testDerivative (u ∘ inversion) y i) =ᶠ[𝓝 x]
      (fun y => ∑ k : Fin 4, jacobian k i y*v k y) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact derivative_comp hy (hu.differentiable (by simp) (inversion y)) i
  rw [testDerivative,he.fderiv_eq]
  change testDerivative (fun y => ∑ k : Fin 4, jacobian k i y*v k y) x j = _
  rw [derivative_sum (fun k y => jacobian k i y*v k y)
    (fun k => (differentiableAt_jacobian k i hx).mul (hv k)) j]
  have hvj (k : Fin 4) : testDerivative (v k) x j =
      ∑ l : Fin 4, jacobian l j x*testDerivative (derivative u k) (inversion x) l :=
    derivative_comp hx ((smooth_derivative hu k).differentiable (by simp) (inversion x)) j
  calc
    _ = ∑ k : Fin 4, (second k i j x*derivative u k (inversion x) +
        jacobian k i x*(∑ l : Fin 4, jacobian l j x*testDerivative (derivative u k) (inversion x) l)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [derivative_mul (differentiableAt_jacobian k i hx) (hv k),derivative_jacobian k i j hx,hvj]
      rfl
    _ = _ := by simp only [Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem laplacian_comp_potential {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    {x : Domain} (hx : x ≠ 0) :
    laplacian (u ∘ inversion) x = (potential x)^2*laplacian u (inversion x) -
      4*(potential x)^2*(∑ k : Fin 4, x k*derivative u k (inversion x)) := by
  change (∑ i : Fin 4, testDerivative (fun y => testDerivative (u ∘ inversion) y i) x i) = _
  simp_rw [second_comp hu hx]
  rw [Finset.sum_add_distrib]
  have hfirst : (∑ i : Fin 4, ∑ k : Fin 4, second k i i x*derivative u k (inversion x)) =
      -4*(potential x)^2*(∑ k : Fin 4, x k*derivative u k (inversion x)) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,trace_second]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hsecond : (∑ i : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      jacobian k i x*jacobian l i x*testDerivative (derivative u k) (inversion x) l) =
      (potential x)^2*laplacian u (inversion x) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ k : Fin 4, ∑ l : Fin 4, (∑ i : Fin 4, jacobian k i x*jacobian l i x)*
          testDerivative (derivative u k) (inversion x) l := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = _ := by
        simp_rw [jacobian_orthogonal _ _ hx]
        simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,
          Finset.mem_univ,ite_true]
        rw [laplacian,Finset.mul_sum]
        rfl
  rw [hfirst,hsecond]
  ring

/-- Exact scalar composition formula for genuine inversion in R4. -/
theorem laplacian_comp {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    {x : Domain} (hx : x ≠ 0) :
    laplacian (u ∘ inversion) x = (‖x‖^4)⁻¹*laplacian u (inversion x) -
      4*(‖x‖^4)⁻¹*(∑ k : Fin 4, x k*derivative u k (inversion x)) := by
  have hp : (potential x)^2 = (‖x‖^4)⁻¹ := by
    simp only [potential,squareNorm,← inv_pow,← pow_mul]
  simpa only [hp] using laplacian_comp_potential hu hx

end
end YangMillsUniqueness.Spatial.KelvinInversionLaplacian
