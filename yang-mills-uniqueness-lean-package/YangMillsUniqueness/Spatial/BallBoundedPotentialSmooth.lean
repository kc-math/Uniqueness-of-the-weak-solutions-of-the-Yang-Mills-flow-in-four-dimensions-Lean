import YangMillsUniqueness.Spatial.BallBoundedPotentialUnit

/-!
# A full-ball smooth W1,12-to-bounded-value estimate

Nonconcentric nested balls approach each point while remaining inside the
original ball. Their ordinary means obey the proved Poincare estimate and
a summable geometric bound. This avoids any boundary extension premise.
-/

namespace YangMillsUniqueness.Spatial.BallBoundedPotentialSmooth
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare BallBoundedPotentialDyadic BallBoundedPotentialUnit
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {rank : ℕ}

def center (c x : Domain) (t : ℝ) : Domain := x+t • (c-x)
def volume (c : Domain) (R : ℝ) : ℝ := (domainMeasure (ball c R)).real univ
def factor (c : Domain) (R : ℝ) : ℝ := 1+(volume c R)⁻¹

theorem factor_nonneg (c : Domain) (R : ℝ) : 0 ≤ factor c R := by
  unfold factor volume
  positivity

theorem center_dist (c x : Domain) {t u : ℝ} (htu : t ≤ u) :
    dist (center c x t) (center c x u) = (u-t)*dist c x := by
  rw [dist_eq_norm, show center c x t-center c x u = (t-u) • (c-x) by unfold center; module,
    norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr htu), dist_eq_norm]
  ring

theorem included_ball (c x : Domain) {R t u : ℝ} (hx : x ∈ ball c R)
    (htu : t ≤ u) : ball (center c x t) (t*R) ⊆ ball (center c x u) (u*R) := by
  intro y hy
  rw [mem_ball] at hy ⊢
  have hcx' : dist c x < R := by simpa only [dist_comm] using mem_ball.mp hx
  have hcx : dist c x ≤ R := hcx'.le
  calc
    dist y (center c x u) ≤ dist y (center c x t)+dist (center c x t) (center c x u) := dist_triangle _ _ _
    _ = dist y (center c x t)+(u-t)*dist c x := by rw [center_dist c x htu]
    _ < t*R+(u-t)*R := add_lt_add_of_lt_of_le hy (mul_le_mul_of_nonneg_left hcx (sub_nonneg.mpr htu))
    _ = u*R := by ring

theorem rpow_volume_bound {V : ℝ} (hV : 0 ≤ V) : V^(5/6 : ℝ) ≤ 1+V := by
  by_cases h : V ≤ 1
  · exact (Real.rpow_le_one hV h (by norm_num)).trans (by linarith)
  · exact (Real.rpow_le_self_of_one_le (le_of_not_ge h) (by norm_num)).trans (by linarith)

theorem coefficient_bound {V R t : ℝ} (hV : 0 < V) (hR : 0 < R) (ht : 0 < t) :
    64*(R*t^3)^2*(V*(t/2)^12)⁻¹*(V*t^12)^(5/6 : ℝ) ≤
      (512*R*(1+V⁻¹)*t^2)^2 := by
  have hp : (V*t^12)^(5/6 : ℝ) ≤ (1+V)*t^10 := by
    rw [Real.mul_rpow hV.le (by positivity)]
    have he : (t^12)^(5/6 : ℝ) = t^10 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      norm_num
    rw [he]
    exact mul_le_mul_of_nonneg_right (rpow_volume_bound hV.le) (by positivity)
  apply (mul_le_mul_of_nonneg_left hp (show 0 ≤ 64*(R*t^3)^2*(V*(t/2)^12)⁻¹ by positivity)).trans
  have hInv : 0 ≤ V⁻¹ := inv_nonneg.mpr hV.le
  have hsq : 1+V⁻¹ ≤ (1+V⁻¹)^2 := by nlinarith [sq_nonneg V⁻¹]
  have he : 64*(R*t^3)^2*(V*(t/2)^12)⁻¹*((1+V)*t^10) =
      (512*R*t^2)^2*(1+V⁻¹) := by
    field_simp
    ring
  rw [he]
  calc
    _ ≤ (512*R*t^2)^2*(1+V⁻¹)^2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = _ := by ring

theorem scaled_volume (c d : Domain) {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : 0 ≤ t) :
    (domainMeasure (ball d (R*t^3))).real univ = volume c R*t^12 := by
  rw [ball_volume_eq d (by positivity), volume, ball_volume_eq c hR.le]
  ring

theorem mean_bound (c : Domain) {R : ℝ} (hR : 0 < R)
    (f : Domain → MatrixFiber rank) (hf : Continuous f) :
    ‖mean (domainMeasure (ball c R)) f‖ ≤
      factor c R*(eLpNorm f 12 (domainMeasure (ball c R))).toReal := by
  have hV : 0 < volume c R := ball_volume_pos c hR
  have h := (norm_mean_sq_le c hR f hf).trans
    (mul_le_mul_of_nonneg_left (integral_sq_le_twelve c R f hf) (by positivity))
  have hh : (volume c R)⁻¹*(volume c R)^(5/6 : ℝ) ≤ (factor c R)^2 := by
    apply (mul_le_mul_of_nonneg_left (rpow_volume_bound hV.le) (inv_nonneg.mpr hV.le)).trans
    unfold factor
    rw [mul_add, inv_mul_cancel₀ hV.ne']
    nlinarith [inv_nonneg.mpr hV.le, sq_nonneg (volume c R)⁻¹]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (factor_nonneg c R) ENNReal.toReal_nonneg)).mp
  have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg (eLpNorm f 12 (domainMeasure (ball c R))).toReal)
  exact h.trans (by simpa only [mul_pow, mul_assoc, volume] using hh')

theorem center_one (c x : Domain) : center c x 1 = c := by simp [center]

theorem radius_succ (n : ℕ) : radius (n+1) = (((1/2 : ℝ)^n)/2)^3 := by
  simp only [radius, pow_succ]
  ring

theorem radius_decreasing (n : ℕ) : radius (n+1) ≤ radius n := by
  rw [radius_succ, radius]
  gcongr
  have ht : 0 ≤ (1/2 : ℝ)^n := by positivity
  linarith

theorem means_step (c : Domain) {R : ℝ} (hR : 0 < R) {x : Domain} (hx : x ∈ ball c R)
    (f : Domain → MatrixFiber rank) (hf : ContDiff ℝ 1 f) (n : ℕ) :
    dist (mean (domainMeasure (ball (center c x (radius n)) (R*radius n))) f)
      (mean (domainMeasure (ball (center c x (radius (n+1))) (R*radius (n+1)))) f) ≤
        (512*R*factor c R*(eLpNorm (coordinateGradient f) 12 (domainMeasure (ball c R))).toReal)*(1/4 : ℝ)^n := by
  let t : ℝ := (1/2)^n
  have ht : 0 < t := by dsimp [t]; positivity
  have hinc : ball (center c x (radius (n+1))) (R*radius (n+1)) ⊆
      ball (center c x (radius n)) (R*radius n) := by
    simpa only [mul_comm R] using included_ball c x hx (radius_decreasing n)
  have houter : ball (center c x (radius n)) (R*radius n) ⊆ ball c R := by
    simpa only [mul_comm R, center_one, one_mul] using included_ball c x hx (radius_le_one n)
  have hnorm : (eLpNorm (coordinateGradient f) 12
      (domainMeasure (ball (center c x (radius n)) (R*radius n)))).toReal ≤
      (eLpNorm (coordinateGradient f) 12 (domainMeasure (ball c R))).toReal := by
    apply ENNReal.toReal_mono
      (continuous_memLp_ball c R (coordinateGradient f) (continuous_coordinateGradient hf) 12).eLpNorm_ne_top
    exact eLpNorm_mono_measure _ (Measure.restrict_mono houter le_rfl)
  have h := included_mean_difference_twelve_sq
    (center c x (radius n)) (center c x (radius (n+1)))
    (mul_pos hR (radius_pos (n+1))) (mul_pos hR (radius_pos n)) hinc f hf
  rw [radius_succ] at h
  change _ ≤ 64*(R*t^3)^2*((domainMeasure (ball _ (R*(t/2)^3))).real univ)⁻¹*
    ((domainMeasure (ball _ (R*t^3))).real univ)^(5/6 : ℝ)*_ at h
  rw [scaled_volume c _ hR (by positivity), scaled_volume c _ hR ht.le] at h
  have hb := mul_le_mul_of_nonneg_right (coefficient_bound (ball_volume_pos c hR) hR ht)
    (sq_nonneg (eLpNorm (coordinateGradient f) 12
      (domainMeasure (ball (center c x (radius n)) (R*radius n)))).toReal)
  have hsq := h.trans hb
  have hs : dist (mean (domainMeasure (ball (center c x (radius n)) (R*radius n))) f)
      (mean (domainMeasure (ball (center c x (radius (n+1))) (R*radius (n+1)))) f) ≤
      512*R*factor c R*t^2*(eLpNorm (coordinateGradient f) 12
        (domainMeasure (ball (center c x (radius n)) (R*radius n)))).toReal := by
    rw [dist_eq_norm, norm_sub_rev, radius_succ]
    apply (sq_le_sq₀ (norm_nonneg _) (by
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR.le)
        (factor_nonneg c R)) (sq_nonneg t)) ENNReal.toReal_nonneg)).mp
    simpa only [mul_pow, factor, radius, volume] using hsq
  have he : t^2 = (1/4 : ℝ)^n := by
    dsimp [t]
    rw [pow_two, ← mul_pow]
    norm_num
  apply hs.trans
  calc
    _ ≤ 512*R*factor c R*t^2*(eLpNorm (coordinateGradient f) 12 (domainMeasure (ball c R))).toReal :=
      mul_le_mul_of_nonneg_left hnorm (by
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR.le) (factor_nonneg c R)) (sq_nonneg t))
    _ = _ := by rw [he]; ring

theorem means_tendsto (c : Domain) {R : ℝ} (hR : 0 < R) {x : Domain} (hx : x ∈ ball c R)
    (f : Domain → MatrixFiber rank) (hf : Continuous f) :
    Tendsto (fun n => mean (domainMeasure (ball (center c x (radius n)) (R*radius n))) f)
      atTop (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hfδ⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) (ε/2) (by positivity)
  have he : ∀ᶠ n in atTop, (2*R)*radius n < δ :=
    (tendsto_order.mp (radius_tendsto.const_mul (2*R))).2 δ (by simpa using hδ)
  filter_upwards [he] with n hn
  rw [dist_eq_norm, mean_sub_const _ (mul_pos hR (radius_pos n)) f hf (f x)]
  apply (norm_mean_le_of_bound _ (mul_pos hR (radius_pos n)) (fun y => f y-f x) (ε/2) ?_).trans_lt (by linarith)
  intro y hy
  have hcenter : dist (center c x (radius n)) x = radius n*dist c x := by
    rw [dist_eq_norm, show center c x (radius n)-x = radius n • (c-x) by unfold center; module,
      norm_smul, Real.norm_of_nonneg (radius_pos n).le, dist_eq_norm]
  have hyx : dist y x < δ := by
    calc
      dist y x ≤ dist y (center c x (radius n))+dist (center c x (radius n)) x := dist_triangle _ _ _
      _ < R*radius n+radius n*R := add_lt_add_of_lt_of_le (mem_ball.mp hy) (by
        rw [hcenter]
        exact mul_le_mul_of_nonneg_left (by simpa only [dist_comm] using (mem_ball.mp hx).le) (radius_pos n).le)
      _ = (2*R)*radius n := by ring
      _ < δ := hn
  exact le_of_lt (by simpa only [dist_eq_norm] using hfδ hyx)

theorem norm_value_le (c : Domain) {R : ℝ} (hR : 0 < R)
    (f : Domain → MatrixFiber rank) (hf : ContDiff ℝ 1 f) {x : Domain} (hx : x ∈ ball c R) :
    ‖f x‖ ≤ factor c R * ((eLpNorm f 12 (domainMeasure (ball c R))).toReal +
      (2048/3 : ℝ)*R*(eLpNorm (coordinateGradient f) 12 (domainMeasure (ball c R))).toReal) := by
  have hd := dist_le_of_le_geometric_of_tendsto₀ (r := (1/4 : ℝ))
    (C := 512*R*factor c R*(eLpNorm (coordinateGradient f) 12 (domainMeasure (ball c R))).toReal)
    (by norm_num) (means_step c hR hx f hf) (means_tendsto c hR hx f hf.continuous)
  have hzero : radius 0 = 1 := by norm_num [radius]
  rw [hzero, center_one, mul_one] at hd
  have htri : ‖f x‖ ≤ ‖mean (domainMeasure (ball c R)) f‖ +
      dist (mean (domainMeasure (ball c R)) f) (f x) := by
    have hh := dist_triangle (f x) (mean (domainMeasure (ball c R)) f) 0
    rw [dist_zero_right, dist_zero_right, dist_comm (f x), add_comm] at hh
    exact hh
  apply htri.trans
  have hh := add_le_add (mean_bound c hR f hf.continuous) hd
  convert hh using 1
  ring

end
end YangMillsUniqueness.Spatial.BallBoundedPotentialSmooth
