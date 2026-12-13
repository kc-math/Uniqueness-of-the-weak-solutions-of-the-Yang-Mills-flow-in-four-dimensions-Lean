import YangMillsUniqueness.Spatial.BallCriticalNeumannInverse
import YangMillsUniqueness.Spatial.BallCriticalNeumannRegularity
import YangMillsUniqueness.Spatial.LieNeumannBoundaryInverse
import YangMillsUniqueness.Spatial.SubspaceConnectionApproximation

/-!
# Actual Lie-algebra membership for critical Neumann solutions

The existing variational inverse preserves the compact group's actual
Lie algebra. Genuine weak derivative uniqueness also forces every weak
Hessian of a Lie-valued gradient into that same algebra, without an
irreducibility or second-derivative membership premise.
-/

namespace YangMillsUniqueness.Spatial.BallCriticalLieNeumann
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakSobolevClosed NeumannSmoothIdentification NeumannHessianOperator
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}

theorem variational_inverse_mem (hr : 0 < r) (G : ClosedMatrixGroup rank)
    (a : BallCriticalNeumannInverse.Coefficient rank r)
    (hs : 34*(SmoothBallSobolev.smoothConstant : ℝ)*‖a‖ < 1)
    (ha : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i, a x i ∈ G.lie)
    (f : Forcing rank r)
    (hf : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), f.val x ∈ G.lie) :
    let z := NeumannBoundaryData.ballInverse hr a hs (f.val,0)
    (∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), value (ball (0 : Domain) r) z x ∈ G.lie) ∧
    (∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i, gradient (ball (0 : Domain) r) z x i ∈ G.lie) := by
  have hg : ∀ᵐ θ ∂BallTraceEstimate.sphereMeasure,
      (0 : Lp (MatrixFiber rank) 2 BallTraceEstimate.sphereMeasure) θ ∈ G.lie := by
    filter_upwards [Lp.coeFn_zero (MatrixFiber rank) 2 BallTraceEstimate.sphereMeasure] with θ hθ
    rw [hθ]
    exact G.lie.zero_mem
  have h := LieNeumannBoundaryInverse.ballInverse_lie hr G a hs ha (f.val,0) hf hg
  exact ⟨h.1,h.2.1⟩

theorem hessian_mem_of_gradient_mem (L : Submodule ℝ (MatrixFiber rank))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)))
    (H : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)))
    (hH : ∀ j, WeakGradient (ball (0 : Domain) r) (fun x => D x j) (H j))
    (hD : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i, D x i ∈ L) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ j i, H j x i ∈ L := by
  have hj (j : Fin 4) : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i, H j x i ∈ L := by
    let q := coefficientProjection (ball (0 : Domain) r) j D
    have hq : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), q x ∈ L := by
      filter_upwards [coefficientProjection_ae (ball (0 : Domain) r) j D,hD] with x hx hmem
      exact hx ▸ hmem j
    have hw : WeakGradient (ball (0 : Domain) r) q (H j) := by
      apply SmoothWeakGradient.weakGradient_congr (hH j) _ (EventuallyEq.refl _ _)
      exact (coefficientProjection_ae (ball (0 : Domain) r) j D).symm
    have he := SubspaceConnectionApproximation.project_gradient_eq L q (H j) hw hq
    have hae := SubspaceConnectionApproximation.project_ae L 2 (H j)
    rw [he] at hae
    filter_upwards [hae] with x hx
    intro i
    rw [hx,mapCoefficients_apply]
    exact L.starProjection_apply_mem _
  exact ae_all_iff.mpr hj

theorem solution_mem (hr : 0 < r) (G : ClosedMatrixGroup rank)
    (a : BallCriticalNeumannInverse.Coefficient rank r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : BallCriticalNeumannInverse.size rank a < 1)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i, a x i ∈ G.lie)
    (f : Forcing rank r)
    (hf : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), f.val x ∈ G.lie) :
    let z := BallCriticalNeumannInverse.solution rank hr a ha hs f
    (∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), value (ball (0 : Domain) r) z x ∈ G.lie) ∧
    (∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i, gradient (ball (0 : Domain) r) z x i ∈ G.lie) := by
  dsimp only
  rw [BallCriticalNeumannRegularity.solution_eq_ballInverse]
  exact variational_inverse_mem hr G a (BallCriticalNeumannRegularity.energy_small rank a hs) haLie f hf

theorem selected_hessian_mem (hr : 0 < r) (G : ClosedMatrixGroup rank)
    (a : BallCriticalNeumannInverse.Coefficient rank r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : BallCriticalNeumannInverse.size rank a < 1)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i, a x i ∈ G.lie)
    (f : Forcing rank r)
    (hf : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), f.val x ∈ G.lie) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ j i,
      NeumannHessianOperator.selectedRows hr (BallCriticalNeumannInverse.effective rank hr a ha hs f) j x i ∈ G.lie :=
  hessian_mem_of_gradient_mem G.lie _ _
    (BallCriticalNeumannInverse.hessian_weak rank hr a ha hs f) (solution_mem hr G a ha hs haLie f hf).2

theorem hessian_mem (hr : 0 < r) (G : ClosedMatrixGroup rank)
    (a : BallCriticalNeumannInverse.Coefficient rank r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : BallCriticalNeumannInverse.size rank a < 1)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i, a x i ∈ G.lie)
    (f : Forcing rank r)
    (hf : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), f.val x ∈ G.lie) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ j i,
      BallCriticalNeumannInverse.hessian rank hr a ha hs f x j i ∈ G.lie := by
  change ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ j i,
    NeumannHessianOperator.hessianL hr (BallCriticalNeumannInverse.effective rank hr a ha hs f) x j i ∈ G.lie
  rw [NeumannHessianOperator.hessianL_assemble]
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball (0 : Domain) r)) 2
    (NeumannHessianOperator.selectedRows hr (BallCriticalNeumannInverse.effective rank hr a ha hs f)),
    selected_hessian_mem hr G a ha hs haLie f hf] with x hx hmem
  rw [hx]
  exact hmem

theorem full_weak_solution_lie_hessian (hr : 0 < r) (G : ClosedMatrixGroup rank)
    (a : BallCriticalNeumannInverse.Coefficient rank r)
    (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (hs : BallCriticalNeumannInverse.size rank a < 1)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i, a x i ∈ G.lie)
    (f : Forcing rank r)
    (hf : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), f.val x ∈ G.lie)
    (z : MeanZeroSpace (rank := rank) (ball (0 : Domain) r))
    (hz : ∀ w : SobolevTraceLinear.Space rank 0 r,
      inner ℝ (NeumannBoundaryData.flux (SmoothBallSobolev.strongCriticalBound_ball rank 0 hr)
        (by positivity) a z) (SobolevTraceLinear.graphGradient w) = inner ℝ f.val (SobolevTraceLinear.graphValue w)) :
    (∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), value (ball (0 : Domain) r) z x ∈ G.lie) ∧
    (∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i, gradient (ball (0 : Domain) r) z x i ∈ G.lie) ∧
    ∃ H : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)),
      (∀ j, WeakGradient (ball (0 : Domain) r) (fun x => gradient (ball (0 : Domain) r) z x j) (H j)) ∧
      ‖HilbertArrayLp.assemble (domainMeasure (ball (0 : Domain) r)) 2 H‖ ≤
        (1/(1-BallCriticalNeumannInverse.size rank a))*‖f‖ ∧
      (∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ j i, H j x i ∈ G.lie) := by
  have he := BallCriticalNeumannRegularity.full_weak_solution_eq rank hr a ha hs f z hz
  have hzLie :
      (∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), value (ball (0 : Domain) r) z x ∈ G.lie) ∧
      (∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i, gradient (ball (0 : Domain) r) z x i ∈ G.lie) := by
    rw [he]
    exact solution_mem hr G a ha hs haLie f hf
  obtain ⟨H,hH,hbound⟩ := BallCriticalNeumannRegularity.exists_hessian_of_full_weak_solution rank hr a ha hs f z hz
  exact ⟨hzLie.1,hzLie.2,H,hH,hbound,hessian_mem_of_gradient_mem G.lie _ _ hH hzLie.2⟩

end
end YangMillsUniqueness.Spatial.BallCriticalLieNeumann
