import YangMillsUniqueness.Analysis.CoulombPathTimeFields
import YangMillsUniqueness.Analysis.RelativeQuotientCompactness
import YangMillsUniqueness.Analysis.TimeCoefficientProducts

/-!
# Actual L2 time differences of the Coulomb connection

The candidate formed from the physical difference forcing, the actual
relative derivative and the two critical products equals the literal
backward difference of the connection. Its uniform bound constructs a
weak L2 time velocity; no such velocity is a hypothesis here.
-/

namespace YangMillsUniqueness.CoulombDifferenceEquation

noncomputable section
open MeasureTheory Geometry Spatial Filter Set Metric
open WeakCoulombAlignment RelativeGaugePath CoulombPathTimeFields TimeCoefficientProducts
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r M ρ : ℝ} {G : ClosedMatrixGroup rank}
    (P : Path G c r M ρ) (T : ℝ)
local notation "μₓ" => domainMeasure (ball c r)
local notation "νₜ" => volume.restrict (Icc (0 : ℝ) T)

def candidate (D : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 νₜ)
    (W : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 (volume : Measure ℝ))
    (q₄ : Lp (Lp (MatrixFiber rank) 4 μₓ) 2 νₜ) (h : ℝ) : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 νₜ :=
  D+forcing P T W h+criticalLeft (rank := rank) μₓ νₜ (connectionFour P T h) q₄-
    criticalRight (rank := rank) μₓ νₜ (connectionFour P T 0) q₄

theorem candidate_sub (D : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 νₜ)
    (W : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 (volume : Measure ℝ))
    (q₄ : Lp (Lp (MatrixFiber rank) 4 μₓ) 2 νₜ) (h : ℝ) :
    candidate P T D W q₄ h-D-forcing P T W h =
      criticalLeft (rank := rank) μₓ νₜ (connectionFour P T h) q₄-
        criticalRight (rank := rank) μₓ νₜ (connectionFour P T 0) q₄ := by
  unfold candidate
  abel

theorem norm_candidate_le (D : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 νₜ)
    (W : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 (volume : Measure ℝ))
    (q₄ : Lp (Lp (MatrixFiber rank) 4 μₓ) 2 νₜ) {h : ℝ} (hh : 0 < h) :
    ‖candidate P T D W q₄ h‖ ≤ ‖D‖+‖W‖+2*ρ*‖q₄‖ := by
  have hl : ‖criticalLeft (rank := rank) μₓ νₜ (connectionFour P T h) q₄‖ ≤ ρ*‖q₄‖ :=
    (norm_criticalLeft_le μₓ νₜ _ q₄).trans (mul_le_mul_of_nonneg_right (norm_connectionFour_le P T h) (norm_nonneg q₄))
  have hr : ‖criticalRight (rank := rank) μₓ νₜ (connectionFour P T 0) q₄‖ ≤ ρ*‖q₄‖ :=
    (norm_criticalRight_le μₓ νₜ _ q₄).trans (mul_le_mul_of_nonneg_right (norm_connectionFour_le P T 0) (norm_nonneg q₄))
  unfold candidate
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (norm_forcing_le P T W hh))) hl)) hr).trans_eq (by ring))

theorem candidate_ae (hr : 0 < r)
    (v : Lp (Lp (MatrixFiber rank) 2 μₓ) 2 (volume : Measure ℝ))
    (W : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 (volume : Measure ℝ))
    (hv : ∀ t, (P.node t).gauge.val-(P.node 0).gauge.val = ∫ u in 0..t, v u)
    (hW : ∀ t, (P.node t).physical-(P.node 0).physical = ∫ u in 0..t, W u)
    {h : ℝ} (hh : 0 < h)
    (D : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 νₜ)
    (hD : ∀ᵐ t ∂νₜ, D t = RelativeGaugeDifference.derivative G (P.node (t-h)) (P.node t) h)
    (q₄ : Lp (Lp (MatrixFiber rank) 4 μₓ) 2 νₜ)
    (hq₄ : ∀ᵐ t ∂νₜ, q₄ t =ᵐ[μₓ] quotient P (Icc (0 : ℝ) T) v h t) :
    candidate P T D W q₄ h =ᵐ[νₜ] fun t => h⁻¹ • ((P.node t).connection.two-(P.node (t-h)).connection.two) := by
  let F := forcing P T W h
  let L := criticalLeft (rank := rank) μₓ νₜ (connectionFour P T h) q₄
  let R := criticalRight (rank := rank) μₓ νₜ (connectionFour P T 0) q₄
  filter_upwards [Lp.coeFn_sub (D+F+L) R, Lp.coeFn_add (D+F) L, Lp.coeFn_add D F,
    hD, forcing_ae P T W hW hh, criticalLeft_ae μₓ νₜ (connectionFour P T h) q₄,
    criticalRight_ae μₓ νₜ (connectionFour P T 0) q₄, connectionFour_ae P T h,
    connectionFour_ae P T 0, hq₄, quotient_ae P (Icc (0 : ℝ) T) v hv hh] with t ho ha hb hd hf hl hr₀ hap hac hqt hq
  change (D+F+L-R) t = _
  rw [ho]
  change (D+F+L) t-R t = _
  rw [ha]
  change ((D+F) t+L t)-R t = _
  rw [hb]
  change (D t+F t+L t)-R t = _
  rw [hap] at hl
  rw [hac] at hr₀
  simp only [sub_zero] at hr₀
  rw [hq] at hqt
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (D t+F t+L t) (R t), Lp.coeFn_add (D t+F t) (L t), Lp.coeFn_add (D t) (F t),
    Lp.coeFn_smul h⁻¹ ((P.node t).connection.two-(P.node (t-h)).connection.two),
    Lp.coeFn_sub (P.node t).connection.two (P.node (t-h)).connection.two,
    RelativeGaugeDifference.equation G (P.node (t-h)) (P.node t) hr h,
    hf, hl, hr₀, hqt,
    (P.node (t-h)).connection.four_ae.trans (P.node (t-h)).connection.two_ae.symm,
    (P.node t).connection.four_ae.trans (P.node t).connection.two_ae.symm] with x hos has hbs hss hds he hfx hlx hrx hqx hax hbx
  have hdx : D t x = RelativeGaugeDifference.derivative G (P.node (t-h)) (P.node t) h x := congrArg (fun d => d x) hd
  rw [hos, hss]
  change ((D t+F t+L t) x-R t x) = h⁻¹ • (((P.node t).connection.two-(P.node (t-h)).connection.two) x)
  rw [has]
  change ((D t+F t) x+L t x)-R t x = _
  rw [hbs, hds]
  ext i
  simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, Pi.sub_apply]
  change (D t x i+F t x i+L t x i)-R t x i = h⁻¹ • ((P.node t).connection.two x i-(P.node (t-h)).connection.two x i)
  rw [hfx i, hlx i, hrx i, hqx, hax, hbx]
  have hei := he i
  rw [← hdx] at hei
  exact (by abel : (D t x i+MatrixFiber.transpose ((P.node (t-h)).gauge.val x)*
    (h⁻¹ • ((P.node t).physical x i-(P.node (t-h)).physical x i))*(P.node t).gauge.val x+
    (P.node (t-h)).connection.two x i*relativeValue P h t x)-relativeValue P h t x*(P.node t).connection.two x i =
    D t x i+((P.node (t-h)).connection.two x i*relativeValue P h t x-relativeValue P h t x*(P.node t).connection.two x i)+
      MatrixFiber.transpose ((P.node (t-h)).gauge.val x)*(h⁻¹ • ((P.node t).physical x i-(P.node (t-h)).physical x i))*(P.node t).gauge.val x).trans hei.symm

end
end YangMillsUniqueness.CoulombDifferenceEquation
