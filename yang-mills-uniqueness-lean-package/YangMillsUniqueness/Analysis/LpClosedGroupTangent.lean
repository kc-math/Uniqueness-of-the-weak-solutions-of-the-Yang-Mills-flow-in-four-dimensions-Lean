import YangMillsUniqueness.Geometry.ClosedGroupSecants
import YangMillsUniqueness.Analysis.ClosedTargetLimit
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Time tangency of differentiable spatial L2 group-valued curves

Strong L2 difference quotients have an almost-everywhere convergent
subsequence. Only the resulting countable collection of group constraints
is intersected. The finite-dimensional group-secant theorem then gives
Lie membership of the actual L2 time derivative at almost every spatial
point. No pointwise-in-space time differentiability premise is used.
-/

namespace YangMillsUniqueness.LpClosedGroupTangent

noncomputable section
open MeasureTheory Geometry Filter Set
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {rank : ℕ}
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem logarithmicDerivative_mem_lie (G : ClosedMatrixGroup rank)
    {f : ℝ → Lp (MatrixFiber rank) 2 μ} {V : Lp (MatrixFiber rank) 2 μ} {t : ℝ}
    (hd : HasDerivAt f V t)
    (hG : ∀ u, ∀ᵐ x ∂μ, f u x ∈ G.carrier) :
    ∀ᵐ x ∂μ, MatrixFiber.transpose (f t x)*V x ∈ G.lie := by
  let c : ℕ → ℝ := fun n => (n : ℝ)+1
  let Q : ℕ → Lp (MatrixFiber rank) 2 μ := fun n => f (t+(c n)⁻¹)
  let q : ℕ → Lp (MatrixFiber rank) 2 μ := fun n => c n • (Q n-f t)
  have hc : Tendsto c atTop atTop := by
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n => (c n)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp hc
  have hq : Tendsto q atTop (𝓝 V) := by
    simpa only [q, Q, Function.comp_def, inv_inv] using hd.tendsto_slope_zero_right.comp hh
  obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hq).exists_seq_tendsto_ae
  have hmem : ∀ᵐ x ∂μ, ∀ n, Q n x ∈ G.carrier :=
    ae_all_iff.mpr (fun n => hG _)
  have hcoe : ∀ᵐ x ∂μ, ∀ n, q n x = c n • (Q n x-f t x) := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [Lp.coeFn_smul (c n) (Q n-f t), Lp.coeFn_sub (Q n) (f t)] with x hs hd
    rw [hs]
    change c n • ((Q n-f t) x) = _
    rw [hd]
    rfl
  have hc' : Tendsto (fun n => ‖c (ns n)‖) atTop atTop := by
    have he : (fun n => ‖c (ns n)‖) = fun n => c (ns n) := by
      funext n
      exact Real.norm_of_nonneg (by dsimp [c]; positivity)
    rw [he]
    exact hc.comp hns.tendsto_atTop
  filter_upwards [hG t, hmem, hcoe, hlim] with x hx hmx hcx hlx
  let u : G.Point := ⟨f t x, hx⟩
  have hdx : Tendsto (fun n => c (ns n) • (Q (ns n) x-f t x)) atTop (𝓝 (V x)) :=
    hlx.congr (fun n => hcx (ns n))
  apply G.secant_limit_mem_lie u (c := fun n => c (ns n)) (d := fun n => Q (ns n) x-f t x) ?_ hc' hdx
  apply Eventually.of_forall
  intro n
  change f t x+(Q (ns n) x-f t x) ∈ G.carrier
  have he : f t x+(Q (ns n) x-f t x) = Q (ns n) x := by abel
  rw [he]
  exact hmx (ns n)

end
end YangMillsUniqueness.LpClosedGroupTangent
