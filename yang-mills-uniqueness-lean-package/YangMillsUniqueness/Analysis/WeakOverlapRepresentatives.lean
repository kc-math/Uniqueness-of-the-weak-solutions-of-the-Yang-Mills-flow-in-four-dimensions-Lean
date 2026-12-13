import YangMillsUniqueness.Analysis.WeakForcedSkewEstimate
import YangMillsUniqueness.Analysis.OverlapRepresentatives
import YangMillsUniqueness.Analysis.FiniteMeasureLp

/-!
# Spatial L4 overlap control from actual weak time equations

The raw overlap has a genuine distributional time derivative with L2
velocity. Pointwise time L2 membership of the temporal error fields is
derived from their actual L2-time/L4-space classes and joint measurable
representatives. The proved weak skew-ODE estimate and spatial Minkowski
then give the endpoint estimate, without classical time differentiability.
-/

namespace YangMillsUniqueness.WeakOverlapRepresentatives

noncomputable section
open MeasureTheory Set Filter Geometry
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

section TimeL2
variable {P V : Type*} [MeasurableSpace P] {ν : Measure P} [SFinite ν]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem integral_norm_sq (q : Lp V 2 μ) :
    (∫ x, ‖q x‖ ^ 2 ∂μ) = ‖q‖ ^ 2 := by
  calc
    _ = ∫ x, inner ℝ (q x) (q x) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun _ => (real_inner_self_eq_norm_sq _).symm)
    _ = inner ℝ q q := rfl
    _ = _ := real_inner_self_eq_norm_sq _

variable [IsFiniteMeasure μ]

/-- The raw representative has L2 time sections almost everywhere in space,
derived from the actual L2-time/L4-space classes on a finite-volume chart. -/
theorem ae_time_memLp_two_of_L2_L4
    (S : P → Lp V 4 μ) (s : P → X → V) (hS : MemLp S 2 ν)
    (hr : ∀ t, S t =ᵐ[μ] s t)
    (hm : AEStronglyMeasurable (fun p : P × X => s p.1 p.2) (ν.prod μ)) :
    ∀ᵐ x ∂μ, MemLp (fun t => s t x) 2 ν := by
  let R : Lp V 4 μ →L[ℝ] Lp V 2 μ := FiniteMeasureLp.fourToTwo μ
  have hR : MemLp (fun t => R (S t)) 2 ν := R.comp_memLp' hS
  have heq (t : P) : (fun x => ‖s t x‖ ^ 2) =ᵐ[μ]
      fun x => ‖R (S t) x‖ ^ 2 := by
    filter_upwards [hr t, FiniteMeasureLp.fourToTwo_ae μ (S t)] with x hx hy
    change ‖s t x‖ ^ 2 = ‖FiniteMeasureLp.fourToTwo μ (S t) x‖ ^ 2
    rw [hy, hx]
  have hs (t : P) : Integrable (fun x => ‖s t x‖ ^ 2) μ :=
    ((Lp.memLp (R (S t))).integrable_norm_pow (by decide : 2 ≠ 0)).congr (heq t).symm
  have hn (t : P) : (∫ x, ‖s t x‖ ^ 2 ∂μ) = ‖R (S t)‖ ^ 2 := by
    rw [integral_congr_ae (heq t)]
    exact integral_norm_sq _
  have hprod : Integrable (fun p : P × X => ‖s p.1 p.2‖ ^ 2) (ν.prod μ) := by
    apply (integrable_prod_iff (hm.norm.pow 2)).mpr
    refine ⟨Eventually.of_forall hs, ?_⟩
    have he : (fun t => ∫ x, ‖‖s t x‖ ^ 2‖ ∂μ) = fun t => ‖R (S t)‖ ^ 2 := by
      funext t
      simp only [norm_pow, norm_norm]
      exact hn t
    change Integrable (fun t => ∫ x, ‖‖s t x‖ ^ 2‖ ∂μ) ν
    rw [he]
    exact hR.integrable_norm_pow (by decide : 2 ≠ 0)
  filter_upwards [hm.prodMk_right, hprod.prod_left_ae] with x hmx hix
  exact (memLp_two_iff_integrable_sq_norm hmx).mpr hix

end TimeL2

/-- Actual weak-in-time overlap equations imply the spatial L4 endpoint estimate.
All time regularity concerns the raw fields. Per-time spatial AE identifications
with the actual L4 classes suffice, and no pointwise norm bound is assumed. -/
theorem matrix_overlap_l4_sq_bound_of_weak_representatives
    [IsFiniteMeasure μ] {rank : ℕ} {T : ℝ} (hT : 0 < T)
    (H : Lp (MatrixFiber rank) 4 μ)
    (h v Q si sj s₁ s₂ : ℝ → X → MatrixFiber rank)
    (S₁ S₂ : ℝ → Lp (MatrixFiber rank) 4 μ)
    (hS₁ : MemLp S₁ 2 (volume.restrict (Icc 0 T)))
    (hS₂ : MemLp S₂ 2 (volume.restrict (Icc 0 T)))
    (hrH : H =ᵐ[μ] h T)
    (hr₁ : ∀ t, S₁ t =ᵐ[μ] s₁ t) (hr₂ : ∀ t, S₂ t =ᵐ[μ] s₂ t)
    (hm₁ : AEStronglyMeasurable (fun p : ℝ × X => s₁ p.1 p.2)
      ((volume.restrict (Icc 0 T)).prod μ))
    (hm₂ : AEStronglyMeasurable (fun p : ℝ × X => s₂ p.1 p.2)
      ((volume.restrict (Icc 0 T)).prod μ))
    (hh : ∀ᵐ x ∂μ, ContinuousOn (fun t => h t x) (Icc 0 T))
    (hv : ∀ᵐ x ∂μ, MemLp (fun t => v t x) 2 (volume.restrict (Icc 0 T)))
    (hweak : ∀ᵐ x ∂μ, Model.HasWeakTimeDerivative (fun t => h t x) (fun t => v t x) T)
    (hQl : ∀ᵐ x ∂μ, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      MatrixFiber.transpose (Q t x) * Q t x = 1)
    (hQr : ∀ᵐ x ∂μ, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Q t x * MatrixFiber.transpose (Q t x) = 1)
    (hsi : ∀ᵐ x ∂μ, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      MatrixFiber.transpose (si t x) = -(si t x))
    (hsj : ∀ᵐ x ∂μ, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      MatrixFiber.transpose (sj t x) = -(sj t x))
    (hODE : ∀ᵐ x ∂μ, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      v t x = h t x * sj t x - si t x * h t x +
        (Q t x * s₂ t x - s₁ t x * Q t x))
    (hzero : ∀ᵐ x ∂μ, h 0 x = 0) :
    ‖H‖ ^ 2 ≤ 8 * T * ∫ t in Icc 0 T, (‖S₁ t‖ ^ 2 + ‖S₂ t‖ ^ 2) := by
  have hs₁ := ae_time_memLp_two_of_L2_L4 S₁ s₁ hS₁ hr₁ hm₁
  have hs₂ := ae_time_memLp_two_of_L2_L4 S₂ s₂ hS₂ hr₂ hm₂
  have hpoint : ∀ᵐ x ∂μ, ‖((1 / 2 : ℝ) • H) x‖ ≤
      ∫ t in Icc 0 T, (‖s₁ t x‖ + ‖s₂ t x‖) := by
    filter_upwards [hs₁, hs₂, hrH, hh, hv, hweak, hQl, hQr, hsi, hsj, hODE, hzero,
      Lp.coeFn_smul (1 / 2 : ℝ) H]
      with x hs₁x hs₂x hHx hhx hvx hwx hQlx hQrx hsix hsjx hOx hzx hscale
    have hb := WeakForcedSkewEstimate.matrix_overlap_norm_le hT hhx hvx hwx hs₁x hs₂x
      hQlx hQrx hsix hsjx hOx hzx T ⟨hT.le, le_rfl⟩
    rw [hscale]
    change ‖(1 / 2 : ℝ) • H x‖ ≤ _
    rw [hHx, norm_smul]
    norm_num only [Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
    linarith
  have hb := OverlapRepresentatives.norm_sq_le_time_integral_of_raw_pointwise_bound
    ((1 / 2 : ℝ) • H) S₁ S₂ s₁ s₂ hT.le hS₁ hS₂ hr₁ hr₂ hm₁ hm₂ hpoint
  have hscale : ‖(1 / 2 : ℝ) • H‖ ^ 2 = (1 / 4 : ℝ) * ‖H‖ ^ 2 := by
    rw [norm_smul]
    norm_num
    ring
  rw [hscale, sub_zero] at hb
  linarith

end
end YangMillsUniqueness.WeakOverlapRepresentatives
