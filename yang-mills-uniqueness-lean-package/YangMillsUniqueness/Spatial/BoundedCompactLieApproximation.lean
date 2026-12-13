import YangMillsUniqueness.Spatial.BoundedLieMollification
import YangMillsUniqueness.Spatial.CompactMollifierSupport

/-! Constructed compactly supported smooth approximation of actual bounded
Lie-valued global W1,2 data. The original bound is retained pointwise,
every approximant remains in the chosen open domain, and both actual
value and gradient converge in L2. No approximation sequence is supplied. -/

namespace YangMillsUniqueness.Spatial.BoundedCompactLieApproximation
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
variable {rank : ℕ}

theorem exists_approximation (G : ClosedMatrixGroup rank)
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (hweak : WeakGradient univ q D) {C : ℝ} (hbound : ∀ᵐ x ∂volume, ‖q x‖≤C)
    (hLie : ∀ᵐ x ∂volume, q x∈G.lie) {K U : Set Domain} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K⊆U) (hsupport : ∀ᵐ x ∂volume, x∉K → q x=0) :
    ∃ (f : ℕ → Domain → MatrixFiber rank)
      (qₙ : ℕ → Lp (MatrixFiber rank) 2 (volume : Measure Domain))
      (Dₙ : ℕ → Lp (CoefficientFiber rank) 2 (volume : Measure Domain)),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n)) ∧
      (∀ n x, ‖f n x‖≤C) ∧ (∀ n x, f n x∈G.lie) ∧
      (∀ n, HasCompactSupport (f n)) ∧ (∀ n, tsupport (f n)⊆U) ∧
      (∀ n, qₙ n =ᵐ[volume] f n) ∧
      (∀ n, Dₙ n =ᵐ[volume] fun x => WithLp.toLp 2 (fun i : Fin 4 =>
        fderiv ℝ (f n) x (EuclideanSpace.single i 1))) ∧
      Tendsto qₙ atTop (𝓝 q) ∧ Tendsto Dₙ atTop (𝓝 D) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (CompactMollifierSupport.eventually_support_subset q hsupport hU hK hKU)
  obtain ⟨hs,hv,hD,hvl,hDl⟩ := LpMollification.global_weakSobolev_smoothing
    LpMollification.shrinkingBump_radius_tendsto q D hweak
  refine ⟨fun n => WeakDerivativeConvolution.smooth ((LpMollification.shrinkingBump (n+N)).normed volume) q,
    fun n => LpMollification.average (LpMollification.shrinkingBump (n+N)) q,
    fun n => LpMollification.average (LpMollification.shrinkingBump (n+N)) D,
    fun n => hs (n+N),?_,?_,?_,?_,fun n => hv (n+N),fun n => hD (n+N),
    hvl.comp (tendsto_add_atTop_nat N),hDl.comp (tendsto_add_atTop_nat N)⟩
  · intro n x
    exact BoundedLieMollification.norm_smooth_le (LpMollification.shrinkingBump (n+N)) q hbound x
  · intro n x
    exact BoundedLieMollification.smooth_lie (LpMollification.shrinkingBump (n+N)) q hbound G hLie x
  · intro n
    exact CompactMollifierSupport.compact_support (LpMollification.shrinkingBump (n+N)) q hsupport hK
  · intro n
    exact hN (n+N) (Nat.le_add_left N n)

end
end YangMillsUniqueness.Spatial.BoundedCompactLieApproximation
