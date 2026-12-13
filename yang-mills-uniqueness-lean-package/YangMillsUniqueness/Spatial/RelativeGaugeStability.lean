import YangMillsUniqueness.Spatial.RelativeGaugeSobolev
import YangMillsUniqueness.Spatial.SmallCoulombRepresentative
import YangMillsUniqueness.Spatial.CoulombStability
import YangMillsUniqueness.Spatial.OrthogonalCoefficientAction

/-!
# Spatial stability for relative gauges of the actual node connections

The forced relative equation and its L2 error are constructed from the
two actual weak spatial gauge equations. The proved critical ball bound
and normal Coulomb tests then bound the relative derivative by the actual
physical L2 difference. This supplies the spatial part of the discrete
generator energy, without a physical spatial H1 assumption.
-/

namespace YangMillsUniqueness.Spatial.RelativeGaugeStability

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ClosedGroupLogarithmLp SmallCoulombClosure
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}

theorem norm_gradient_le_physical_difference (hr : 0 < r) (G : ClosedMatrixGroup rank)
    (R S : Value (μ := domainMeasure (ball c r)) G)
    (D E A B : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (a b : Representative (rank := rank) c r)
    (hD : WeakGradient (ball c r) R.val D) (hE : WeakGradient (ball c r) S.val E)
    (hDR : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, D x i = R.val x*a.two x i-A x i*R.val x)
    (hES : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, E x i = S.val x*b.two x i-B x i*S.val x)
    (ha : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, a.four x i ∈ G.lie)
    (hb : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, b.four x i ∈ G.lie)
    (hsmall : (17*(SmoothBallSobolev.smoothConstant : ℝ))*(‖a.four‖+‖b.four‖) ≤ 1/2) :
    ‖RelativeGaugeSobolev.gradient G R S D E‖ ≤ 2*‖A-B‖ := by
  let q := RelativeGaugeSobolev.relative G R S
  let F := RelativeGaugeSobolev.gradient G R S D E
  let Q : OrthogonalCoefficientAction.Value (rank := rank) (μ := domainMeasure (ball c r)) :=
    ⟨R.val, R.property.mono fun _ hx => G.orthogonal _ hx⟩
  let P : OrthogonalCoefficientAction.Value (rank := rank) (μ := domainMeasure (ball c r)) :=
    ⟨S.val, S.property.mono fun _ hx => G.orthogonal _ hx⟩
  let H := OrthogonalCoefficientAction.action Q P (A-B)
  have hq : SobolevTest (ball c r) q F :=
    ⟨Lp.memLp q, Lp.memLp F, RelativeGaugeSobolev.weakGradient G R S hr D E hD hE⟩
  have he : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
      F x i = q x*b.four x i-a.four x i*q x+H x i := by
    filter_upwards [RelativeGaugeSobolev.forced_equation G R S hr D E A B a.two b.two hD hDR hES,
      OrthogonalCoefficientAction.action_ae Q P (A-B), Lp.coeFn_sub A B,
      a.four_ae, a.two_ae, b.four_ae, b.two_ae] with x hf hh hd ha₄ ha₂ hb₄ hb₂
    intro i
    have hax : a.two x = a.four x := ha₂.trans ha₄.symm
    have hbx : b.two x = b.four x := hb₂.trans hb₄.symm
    change RelativeGaugeSobolev.gradient G R S D E x i = _
    rw [hf i, hax, hbx, hh i, hd]
    rfl
  have hCa : WeakNormalCoulomb (ball c r) a.four :=
    WeakCoulombSubtraction.weakNormalCoulomb_congr a.coulomb a.four_ae.symm
  have hCb : WeakNormalCoulomb (ball c r) b.four :=
    WeakCoulombSubtraction.weakNormalCoulomb_congr b.coulomb b.four_ae.symm
  have hbound := CoulombStability.norm_gradient_le_residual_of_compact_valued_gauge
    (ball c r) q F H a.four b.four hq he
    (ha.mono fun x hx i => G.lie_skew (hx i)) (hb.mono fun x hx i => G.lie_skew (hx i))
    hCa hCb (SmoothBallSobolev.criticalPoincareSobolev_ball rank c hr)
    (lt_of_le_of_lt hsmall (by norm_num)) G.isCompact_carrier (RelativeGaugeSobolev.relative_mem G R S)
  have hn : ‖H‖ = ‖A-B‖ := OrthogonalCoefficientAction.norm_action Q P (A-B)
  rw [hn] at hbound
  apply hbound.trans
  apply (div_le_iff₀ (show 0 < 1-(17*(SmoothBallSobolev.smoothConstant : ℝ))*(‖a.four‖+‖b.four‖) by linarith)).mpr
  nlinarith [norm_nonneg (A-B)]

end
end YangMillsUniqueness.Spatial.RelativeGaugeStability
