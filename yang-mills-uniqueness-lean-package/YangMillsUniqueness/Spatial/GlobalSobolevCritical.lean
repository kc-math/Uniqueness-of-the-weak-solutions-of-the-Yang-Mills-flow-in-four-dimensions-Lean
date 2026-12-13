import YangMillsUniqueness.Spatial.GlobalSobolevGraph
import YangMillsUniqueness.Spatial.WeakBallCritical
import YangMillsUniqueness.Spatial.InteriorPoissonH2

/-!
# The actual global H1-to-L4 embedding on R4

The proved ball estimate is applied on arbitrarily large balls, and Fatou
passes through their actual indicator functions. Letting the radius tend
to infinity removes the value term. The resulting L4 representative is
an actual bounded linear map on the complete global weak H1 graph.
-/

namespace YangMillsUniqueness.Spatial.GlobalSobolevCritical

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem eLpNorm_le_with_radius (q : GlobalSobolevGraph.Value rank)
    (D : GlobalSobolevGraph.Gradient rank) (hw : WeakGradient univ q D)
    {R : ℝ} (hR : 0 < R) : eLpNorm q 4 volume ≤
      ENNReal.ofReal ((SmoothBallSobolev.smoothConstant : ℝ) * (‖D‖+(2/R)*‖q‖)) := by
  let r : ℕ → ℝ := fun n => (n : ℝ)+R+1
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hlim (x : Domain) : Tendsto (fun n => (ball (0 : Domain) (r n)).indicator q x)
      atTop (𝓝 (q x)) := by
    obtain ⟨N,hN⟩ := exists_nat_gt (dist x (0 : Domain))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hx : x ∈ ball (0 : Domain) (r n) := mem_ball.mpr (by dsimp [r]; linarith)
    exact (Set.indicator_of_mem hx q).symm
  apply (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n => (Lp.memLp q).aestronglyMeasurable.indicator measurableSet_ball) q
    (Lp.aestronglyMeasurable q)
    (Eventually.of_forall hlim)).trans
  apply liminf_le_of_frequently_le' (Frequently.of_forall ?_)
  intro n
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
  have hb := WeakBallSobolevTransfer.ball_bound_global_representatives (0 : Domain) (hr n)
    SmoothBallSobolev.smoothConstant.coe_nonneg
    (SmoothBallSobolev.smoothInhomogeneousEstimate rank 0 (r n)) q D
    (InteriorPoissonH2.weakGradient_restrict hw (ball 0 (r n)))
  apply hb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hRR : R ≤ r n := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdiv : 2/(r n) ≤ 2/R := div_le_div_of_nonneg_left (by norm_num) hR hRR
  gcongr

theorem memLp_four (q : GlobalSobolevGraph.Value rank)
    (D : GlobalSobolevGraph.Gradient rank) (hw : WeakGradient univ q D) : MemLp q 4 volume :=
  (eLpNorm_le_with_radius q D hw (R := 1) (by norm_num)).trans_lt ENNReal.ofReal_lt_top

def four (z : GlobalSobolevGraph.Space rank) : Lp (MatrixFiber rank) 4 (volume : Measure Domain) :=
  (memLp_four (GlobalSobolevGraph.value z) (GlobalSobolevGraph.gradient z)
    (GlobalSobolevGraph.weak_gradient z)).toLp (GlobalSobolevGraph.value z)

theorem four_ae (z : GlobalSobolevGraph.Space rank) : four z =ᵐ[volume] GlobalSobolevGraph.value z :=
  MemLp.coeFn_toLp _

theorem norm_four_le_with_radius (z : GlobalSobolevGraph.Space rank) {R : ℝ} (hR : 0 < R) :
    ‖four z‖ ≤ (SmoothBallSobolev.smoothConstant : ℝ) *
      (‖GlobalSobolevGraph.gradient z‖+(2/R)*‖GlobalSobolevGraph.value z‖) := by
  rw [four, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (eLpNorm_le_with_radius (GlobalSobolevGraph.value z) (GlobalSobolevGraph.gradient z)
      (GlobalSobolevGraph.weak_gradient z) hR)

theorem norm_four_le_gradient (z : GlobalSobolevGraph.Space rank) :
    ‖four z‖ ≤ (SmoothBallSobolev.smoothConstant : ℝ)*‖GlobalSobolevGraph.gradient z‖ := by
  have hlim : Tendsto (fun n : ℕ => (2/((n : ℝ)+1))*‖GlobalSobolevGraph.value z‖) atTop (𝓝 0) := by
    have hn0 : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hn : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := by
      simpa only [Nat.cast_add, Nat.cast_one] using hn0
    simpa only [zero_mul] using (tendsto_const_nhds.div_atTop hn).mul_const ‖GlobalSobolevGraph.value z‖
  have hb : Tendsto (fun n : ℕ => (SmoothBallSobolev.smoothConstant : ℝ) *
      (‖GlobalSobolevGraph.gradient z‖ + (2/((n : ℝ)+1))*‖GlobalSobolevGraph.value z‖)) atTop
      (𝓝 ((SmoothBallSobolev.smoothConstant : ℝ)*‖GlobalSobolevGraph.gradient z‖)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.add hlim).const_mul (SmoothBallSobolev.smoothConstant : ℝ)
  exact ge_of_tendsto' hb (fun n : ℕ => norm_four_le_with_radius z
    (R := (n : ℝ)+1) (show 0 < (n : ℝ)+1 by positivity))

theorem norm_four_le (z : GlobalSobolevGraph.Space rank) :
    ‖four z‖ ≤ (SmoothBallSobolev.smoothConstant : ℝ)*‖z‖ :=
  (norm_four_le_gradient z).trans (mul_le_mul_of_nonneg_left
    (GlobalSobolevGraph.norm_gradient_le z) SmoothBallSobolev.smoothConstant.coe_nonneg)

def fourLinear : GlobalSobolevGraph.Space rank →ₗ[ℝ] Lp (MatrixFiber rank) 4 (volume : Measure Domain) where
  toFun := four
  map_add' z w := by
    apply Lp.ext
    filter_upwards [four_ae (z+w), four_ae z, four_ae w,
      Lp.coeFn_add (four z) (four w), Lp.coeFn_add (GlobalSobolevGraph.value z) (GlobalSobolevGraph.value w)]
      with x hz hzz hw hx hy
    change four (z+w) x = (four z+four w) x
    rw [hz, hx]
    change (GlobalSobolevGraph.value z+GlobalSobolevGraph.value w) x = _
    rw [hy]
    change _ = four z x+four w x
    rw [hzz,hw]
    rfl
  map_smul' s z := by
    apply Lp.ext
    filter_upwards [four_ae (s • z), four_ae z, Lp.coeFn_smul s (four z),
      Lp.coeFn_smul s (GlobalSobolevGraph.value z)] with x hs hz hx hy
    change four (s • z) x = (s • four z) x
    rw [hs,hx]
    change (s • GlobalSobolevGraph.value z) x = _
    rw [hy]
    change s • GlobalSobolevGraph.value z x = s • four z x
    rw [hz]

def valueFour : GlobalSobolevGraph.Space rank →L[ℝ] Lp (MatrixFiber rank) 4 (volume : Measure Domain) :=
  fourLinear.mkContinuous (SmoothBallSobolev.smoothConstant : ℝ) norm_four_le

theorem valueFour_ae (z : GlobalSobolevGraph.Space rank) : valueFour z =ᵐ[volume] GlobalSobolevGraph.value z := four_ae z

theorem norm_valueFour_le_gradient (z : GlobalSobolevGraph.Space rank) :
    ‖valueFour z‖ ≤ (SmoothBallSobolev.smoothConstant : ℝ)*‖GlobalSobolevGraph.gradient z‖ := norm_four_le_gradient z

theorem norm_valueFour_le : ‖valueFour (rank := rank)‖ ≤ (SmoothBallSobolev.smoothConstant : ℝ) :=
  ContinuousLinearMap.opNorm_le_bound _ SmoothBallSobolev.smoothConstant.coe_nonneg norm_four_le

end
end YangMillsUniqueness.Spatial.GlobalSobolevCritical
