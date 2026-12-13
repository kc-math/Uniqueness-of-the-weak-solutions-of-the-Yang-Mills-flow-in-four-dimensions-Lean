import YangMillsUniqueness.Spatial.BallPoincareExhaustion
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Uniform boundary-layer control for bounded gauge fields

A scalar cutoff between zero and one, equal to one on an inner region,
has an L2 error controlled solely by the volume of the remaining region
and the common pointwise bound. Concentric inner balls make this error
uniformly small. No Sobolev extension across the ball boundary is used.
-/

namespace YangMillsUniqueness.Spatial.BoundaryLayer
noncomputable section
open MeasureTheory Set Filter Metric Geometry
open WeakCoulombAlignment
open scoped ENNReal Topology

section L2
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {μ : Measure X} [IsFiniteMeasure μ]

/-- A pointwise bound gives the actual squared L2 norm bound. -/
theorem norm_sq_le_of_ae_bound (q : Lp H 2 μ) {K : ℝ}
    (hq : ∀ᵐ x ∂μ, ‖q x‖ ≤ K) :
    ‖q‖ ^ 2 ≤ K ^ 2 * μ.real univ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  calc
    _ ≤ ∫ _x, K ^ 2 ∂μ := integral_mono_ae
      ((Lp.memLp q).integrable_norm_pow (by norm_num)) (integrable_const _)
      (hq.mono fun _ hx => pow_le_pow_left₀ (norm_nonneg _) hx 2)
    _ = _ := by simp only [integral_const, smul_eq_mul]; ring

/-- The cutoff error is supported in the complementary boundary region. -/
theorem norm_sub_sq_le_boundary (q v : Lp H 2 μ) {χ : X → ℝ} {S : Set X}
    (hS : MeasurableSet S) {K : ℝ} (hK : 0 ≤ K)
    (hq : ∀ᵐ x ∂μ, ‖q x‖ ≤ K)
    (hχ : ∀ᵐ x ∂μ, χ x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ᵐ x ∂μ, x ∈ S → χ x = 1)
    (hv : v =ᵐ[μ] fun x => χ x • q x) :
    ‖q - v‖ ^ 2 ≤ K ^ 2 * μ.real Sᶜ := by
  have hbound : ∀ᵐ x ∂μ,
      ‖(q - v) x‖ ^ 2 ≤ Sᶜ.indicator (fun _ => K ^ 2) x := by
    filter_upwards [Lp.coeFn_sub q v, hq, hχ, hone, hv] with x hsub hqx hχx honex hvx
    rw [hsub, Pi.sub_apply, hvx]
    by_cases hx : x ∈ S
    · rw [honex hx, one_smul, sub_self, norm_zero, zero_pow (by decide)]
      simp only [mem_compl_iff, hx, not_true_eq_false, not_false_eq_true, indicator_of_notMem]
      exact le_rfl
    · rw [indicator_of_mem (show x ∈ Sᶜ from hx)]
      have heq : q x - χ x • q x = (1 - χ x) • q x := by rw [sub_smul, one_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hχx.2)]
      apply pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hχx.2) (norm_nonneg _))
      calc
        _ ≤ (1 - χ x) * K :=
          mul_le_mul_of_nonneg_left hqx (sub_nonneg.mpr hχx.2)
        _ ≤ 1 * K := mul_le_mul_of_nonneg_right (by linarith [hχx.1]) hK
        _ = K := one_mul K
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  calc
    _ ≤ ∫ x, Sᶜ.indicator (fun _ => K ^ 2) x ∂μ :=
      integral_mono_ae ((Lp.memLp (q - v)).integrable_norm_pow (by norm_num))
        ((integrable_const (K ^ 2)).indicator hS.compl) hbound
    _ = _ := by rw [integral_indicator_const _ hS.compl]; simp only [smul_eq_mul]; ring

end L2

/-- Positive inner radii exhaust the ball in actual volume. -/
theorem boundary_volume_tendsto_zero (x₀ : Domain) {R : ℝ} {r : ℕ → ℝ}
    (hr : Monotone r) (hrR : ∀ n, r n < R) (hlim : Tendsto r atTop (𝓝 R)) :
    Tendsto (fun n => volume.real (ball x₀ R \ ball x₀ (r n))) atTop (𝓝 0) := by
  letI : IsFiniteMeasure (volume.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hv : Tendsto (fun n => volume.real (ball x₀ (r n))) atTop
      (𝓝 (volume.real (ball x₀ R))) := by
    simpa only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply
      MeasurableSet.univ, univ_inter] using
      BallPoincareExhaustion.tendsto_integral_ball x₀ hr hrR hlim
        (integrable_const (μ := volume.restrict (ball x₀ R)) (1 : ℝ))
  have heq (n : ℕ) : volume.real (ball x₀ R \ ball x₀ (r n)) =
      volume.real (ball x₀ R) - volume.real (ball x₀ (r n)) :=
    measureReal_sdiff (ball_subset_ball (hrR n).le) measurableSet_ball measure_ball_lt_top.ne
  simpa only [heq, sub_self] using
    (tendsto_const_nhds (x := volume.real (ball x₀ R))).sub hv

/-- A concrete smooth cutoff with a strict outer margin and a prescribed
inner ball. Its outer support stays strictly inside the original ball. -/
def innerCutoff (x₀ : Domain) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ContDiffBump x₀ where
  rIn := r
  rOut := (r + R) / 2
  rIn_pos := hr
  rIn_lt_rOut := by linarith

theorem innerCutoff_tsupport (x₀ : Domain) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    tsupport (innerCutoff x₀ hr hrR) ⊆ ball x₀ R := by
  rw [ContDiffBump.tsupport_eq]
  apply closedBall_subset_ball
  change (r + R) / 2 < R
  linarith

theorem innerCutoff_one (x₀ : Domain) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {x : Domain} (hx : x ∈ ball x₀ r) : innerCutoff x₀ hr hrR x = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (ball_subset_closedBall hx)

section Ball
variable {rank : ℕ}
local instance finite_ball (x₀ : Domain) (R : ℝ) :
    IsFiniteMeasure (domainMeasure (ball x₀ R)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

/-- Restriction with the same domain-measure notation as the weak graph. -/
def restrictBall (x₀ : Domain) (R : ℝ) :
    Lp (MatrixFiber rank) 2 (volume : Measure Domain) →L[ℝ]
      Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R)) :=
  LpToLpRestrictCLM Domain (MatrixFiber rank) ℝ volume 2 (ball x₀ R)

theorem restrictBall_ae (x₀ : Domain) (R : ℝ)
    (v : Lp (MatrixFiber rank) 2 (volume : Measure Domain)) :
    restrictBall x₀ R v =ᵐ[domainMeasure (ball x₀ R)] v :=
  LpToLpRestrictCLM_coeFn ℝ (ball x₀ R) v

/-- Actual restriction of a global cutoff class satisfies the boundary
error estimate in the original ball's L2 space. -/
theorem ball_cutoff_error_sq (x₀ : Domain) {R r K : ℝ} (hK : 0 ≤ K)
    (φ : ContDiffBump x₀) (hr : φ.rIn = r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R)))
    (v : Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (hq : ∀ᵐ x ∂domainMeasure (ball x₀ R), ‖q x‖ ≤ K)
    (hv : v =ᵐ[volume] fun x => φ x • q x) :
    ‖q - restrictBall x₀ R v‖ ^ 2 ≤
      K ^ 2 * volume.real (ball x₀ R \ ball x₀ r) := by
  have heq : restrictBall x₀ R v
      =ᵐ[domainMeasure (ball x₀ R)] fun x => φ x • q x := by
    filter_upwards [restrictBall_ae x₀ R v,
      ae_mono Measure.restrict_le_self hv] with x hx hy
    exact hx.trans hy
  have hh := norm_sub_sq_le_boundary q
    (restrictBall x₀ R v)
    measurableSet_ball hK hq (Eventually.of_forall fun x => ⟨φ.nonneg, φ.le_one⟩)
    (Eventually.of_forall fun x hx => φ.one_of_mem_closedBall
      (by rw [hr]; exact ball_subset_closedBall hx)) heq
  have hset : (ball x₀ r)ᶜ ∩ ball x₀ R = ball x₀ R \ ball x₀ r := by
    ext x
    simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff, and_comm]
  simpa only [domainMeasure, measureReal_restrict_apply measurableSet_ball.compl, hset] using hh

/-- A single actual smooth cutoff approximates every field in the
pointwise-bounded family, uniformly in the original L2 norm. The global
cutoff representative can be any L2 class with its stated a.e. identity. -/
theorem exists_cutoff_small_error (x₀ : Domain) {R K ε : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ φ : ContDiffBump x₀, tsupport φ ⊆ ball x₀ R ∧
      ∀ (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball x₀ R)))
        (v : Lp (MatrixFiber rank) 2 (volume : Measure Domain)),
        (∀ᵐ x ∂domainMeasure (ball x₀ R), ‖q x‖ ≤ K) →
        (v =ᵐ[volume] fun x => φ x • q x) →
        ‖q - restrictBall x₀ R v‖ < ε := by
  obtain ⟨r, hmono, hr, hlim⟩ := exists_seq_strictMono_tendsto' hR
  have hvol := boundary_volume_tendsto_zero x₀ hmono.monotone (fun n => (hr n).2) hlim
  have hbound : Tendsto (fun n => K ^ 2 * volume.real (ball x₀ R \ ball x₀ (r n)))
      atTop (𝓝 0) := by simpa only [mul_zero] using hvol.const_mul (K ^ 2)
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hbound).2 (ε ^ 2) (sq_pos_of_pos hε)).exists
  let φ := innerCutoff x₀ (hr n).1 (hr n).2
  refine ⟨φ, innerCutoff_tsupport x₀ (hr n).1 (hr n).2, ?_⟩
  intro q v hq hv
  have hb := ball_cutoff_error_sq x₀ hK φ (show φ.rIn = r n from rfl) q v hq hv
  nlinarith [norm_nonneg
    (q - restrictBall x₀ R v)]

end Ball

end
end YangMillsUniqueness.Spatial.BoundaryLayer
