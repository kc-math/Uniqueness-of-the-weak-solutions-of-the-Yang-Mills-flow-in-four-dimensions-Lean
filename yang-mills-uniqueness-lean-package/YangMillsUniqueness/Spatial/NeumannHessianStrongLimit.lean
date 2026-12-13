import YangMillsUniqueness.Spatial.SmoothNeumannHessianLp
import YangMillsUniqueness.Spatial.LocalWeakGradientUniqueness

/-!
# Constructing full-ball Hessians from convergent smooth Neumann data

Convergence of the actual Laplacians supplies an eventual norm bound
with an arbitrary positive error. The smooth estimate and weak derivative
limit construct the Hessian. Uniqueness identifies the derivative obtained
for every error with the same derivative, removing that error from its
bound. Existence of approximants is discharged separately by polynomial
Neumann solvability and density.
-/

namespace YangMillsUniqueness.Spatial.NeumannHessianStrongLimit
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare CompactSupportHodge SmoothNeumannHessianEstimate
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ}

theorem exists_hessian_of_laplacian_limit (c : Domain) {r : ℝ} (hr : 0 < r)
    (u : ℕ → Domain → MatrixFiber rank) (hu : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (u n))
    (hν : ∀ n x, x ∈ sphere c r → (∑ i : Fin 4, (x-c) i • coordDeriv (u n) i x) = 0)
    (Dn : ℕ → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hDn : ∀ n, Dn n =ᵐ[domainMeasure (ball c r)] coordinateGradient (u n))
    (fn : ℕ → Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (hfn : ∀ n, fn n =ᵐ[domainMeasure (ball c r)] laplacian (u n))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) (hD : Tendsto Dn atTop (𝓝 D))
    (f : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) (hf : Tendsto fn atTop (𝓝 f)) :
    ∃ H : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)),
      (∀ j, WeakGradient (ball c r) (fun x => D x j) (H j) ∧ ‖H j‖ ≤ ‖f‖) ∧
      ‖HilbertArrayLp.assemble (domainMeasure (ball c r)) 2 H‖ ≤ 2*‖f‖ := by
  have heps (ε : ℝ) (hε : 0 < ε) :
      ∃ H : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)),
        ∀ j, WeakGradient (ball c r) (fun x => D x j) (H j) ∧ ‖H j‖ ≤ ‖f‖+ε := by
    have he : ∀ᶠ n in atTop, ‖fn n‖ < ‖f‖+ε := hf.norm.eventually (gt_mem_nhds (by linarith))
    obtain ⟨N,hN⟩ := eventually_atTop.mp he
    obtain ⟨H,hH,_⟩ := SmoothNeumannHessianLp.exists_hessian_of_smooth_limit c hr
      (fun n => u (n+N)) (fun n => hu (n+N)) (fun n => hν (n+N))
      (fun n => Dn (n+N)) (fun n => hDn (n+N))
      (fun n => fn (n+N)) (fun n => hfn (n+N)) (M := ‖f‖+ε) (by positivity)
      (fun n => (hN (n+N) (by omega)).le) D (hD.comp (tendsto_add_atTop_nat N))
    exact ⟨H,hH⟩
  obtain ⟨H,hH⟩ := heps 1 (by norm_num)
  have hb (j : Fin 4) : ‖H j‖ ≤ ‖f‖ := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨K,hK⟩ := heps ε hε
    have hEq : H j = K j := by
      apply LocalWeakGradientUniqueness.weakGradient_unique (U := ball c r) isOpen_ball
        (WeakSobolevClosed.coefficientProjection (ball c r) j D)
      · apply SmoothWeakGradient.weakGradient_congr (hH j).1 _ (EventuallyEq.refl _ _)
        exact (WeakSobolevClosed.coefficientProjection_ae (ball c r) j D).symm
      · apply SmoothWeakGradient.weakGradient_congr (hK j).1 _ (EventuallyEq.refl _ _)
        exact (WeakSobolevClosed.coefficientProjection_ae (ball c r) j D).symm
    exact hEq ▸ (hK j).2
  refine ⟨H,fun j => ⟨(hH j).1,hb j⟩,?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [HilbertArrayLp.norm_assemble_two_sq]
  calc
    _ ≤ ∑ _j : Fin 4, ‖f‖^2 := Finset.sum_le_sum fun j _ =>
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg f)).mpr (hb j)
    _ = (2*‖f‖)^2 := by simp; ring

end
end YangMillsUniqueness.Spatial.NeumannHessianStrongLimit
