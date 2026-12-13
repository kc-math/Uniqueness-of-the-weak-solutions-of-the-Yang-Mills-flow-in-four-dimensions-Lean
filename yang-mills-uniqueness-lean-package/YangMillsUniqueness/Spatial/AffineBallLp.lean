import YangMillsUniqueness.Spatial.AffineBallMeasure

/-!
# Genuine affine Lp classes and exact critical norm scaling

The actual compositions with the proved affine ball homeomorphism define
pullback and pushforward on every Lp space. They have literal AE
representatives, are inverse maps and have the exact L2 and L4 norm
factors used by four-dimensional gauge rescaling.
-/

namespace YangMillsUniqueness.Spatial.AffineBallLp
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {V : Type*} [NormedAddCommGroup V]

def pull (c : Domain) {r : ℝ} (hr : 0 < r) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (q : Lp V p (domainMeasure (ball c r))) : Lp V p (domainMeasure (ball (0 : Domain) 1)) :=
  (memLp_comp_forward c hr (Lp.memLp q)).toLp (q ∘ forward c r)

def push (c : Domain) {r : ℝ} (hr : 0 < r) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (q : Lp V p (domainMeasure (ball (0 : Domain) 1))) : Lp V p (domainMeasure (ball c r)) :=
  (memLp_comp_backward c hr (Lp.memLp q)).toLp (q ∘ backward c r)

theorem pull_ae (c : Domain) {r : ℝ} (hr : 0 < r) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (q : Lp V p (domainMeasure (ball c r))) :
    pull c hr p q =ᵐ[domainMeasure (ball (0 : Domain) 1)] fun y => q (forward c r y) :=
  (memLp_comp_forward c hr (Lp.memLp q)).coeFn_toLp

theorem push_ae (c : Domain) {r : ℝ} (hr : 0 < r) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (q : Lp V p (domainMeasure (ball (0 : Domain) 1))) :
    push c hr p q =ᵐ[domainMeasure (ball c r)] fun x => q (backward c r x) :=
  (memLp_comp_backward c hr (Lp.memLp q)).coeFn_toLp

theorem pull_push (c : Domain) {r : ℝ} (hr : 0 < r) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (q : Lp V p (domainMeasure (ball (0 : Domain) 1))) : pull c hr p (push c hr p q)=q := by
  apply Lp.ext
  filter_upwards [pull_ae c hr p (push c hr p q),ae_forward c hr (push_ae c hr p q)] with y hp hq
  exact hp.trans (hq.trans (congrArg q (backward_forward c hr y)))

theorem push_pull (c : Domain) {r : ℝ} (hr : 0 < r) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (q : Lp V p (domainMeasure (ball c r))) : push c hr p (pull c hr p q)=q := by
  apply Lp.ext
  filter_upwards [push_ae c hr p (pull c hr p q),ae_backward c hr (pull_ae c hr p q)] with x hp hq
  exact hp.trans (hq.trans (congrArg q (forward_backward c hr x)))

theorem eLpNorm_comp_forward (c : Domain) {r : ℝ} (hr : 0 < r) (p : ℝ≥0∞) (_hp : p ≠ ∞)
    (f : Domain → V) :
    eLpNorm (fun y => f (forward c r y)) p (domainMeasure (ball (0 : Domain) 1)) =
      ENNReal.ofReal (r⁻¹^4)^((1/p).toReal)*eLpNorm f p (domainMeasure (ball c r)) := by
  have h := (homeomorph c hr).measurableEmbedding.eLpNorm_map_measure
    (g := f) (p := p) (μ := domainMeasure (ball (0 : Domain) 1))
  change eLpNorm f p (Measure.map (forward c r) (domainMeasure (ball (0 : Domain) 1))) =
    eLpNorm (fun y => f (forward c r y)) p (domainMeasure (ball (0 : Domain) 1)) at h
  rw [map_forward c hr,eLpNorm_smul_measure_of_ne_zero
    (c := ENNReal.ofReal (r⁻¹^4)) (by positivity) f p (domainMeasure (ball c r))] at h
  exact h.symm

theorem eLpNorm_comp_backward (c : Domain) {r : ℝ} (hr : 0 < r) (p : ℝ≥0∞) (_hp : p ≠ ∞)
    (f : Domain → V) :
    eLpNorm (fun x => f (backward c r x)) p (domainMeasure (ball c r)) =
      ENNReal.ofReal (r^4)^((1/p).toReal)*eLpNorm f p (domainMeasure (ball (0 : Domain) 1)) := by
  have h := (homeomorph c hr).symm.measurableEmbedding.eLpNorm_map_measure
    (g := f) (p := p) (μ := domainMeasure (ball c r))
  change eLpNorm f p (Measure.map (backward c r) (domainMeasure (ball c r))) =
    eLpNorm (fun x => f (backward c r x)) p (domainMeasure (ball c r)) at h
  rw [map_backward c hr,eLpNorm_smul_measure_of_ne_zero
    (c := ENNReal.ofReal (r^4)) (by positivity) f p (domainMeasure (ball (0 : Domain) 1))] at h
  exact h.symm

theorem norm_pull (c : Domain) {r : ℝ} (hr : 0 < r) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (q : Lp V p (domainMeasure (ball c r))) :
    ‖pull c hr p q‖ = (ENNReal.ofReal (r⁻¹^4)^((1/p).toReal)).toReal*‖q‖ := by
  rw [Lp.norm_def,eLpNorm_congr_ae (pull_ae c hr p q),eLpNorm_comp_forward c hr p hp,
    ENNReal.toReal_mul,← Lp.norm_def]

theorem norm_push (c : Domain) {r : ℝ} (hr : 0 < r) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (q : Lp V p (domainMeasure (ball (0 : Domain) 1))) :
    ‖push c hr p q‖ = (ENNReal.ofReal (r^4)^((1/p).toReal)).toReal*‖q‖ := by
  rw [Lp.norm_def,eLpNorm_congr_ae (push_ae c hr p q),eLpNorm_comp_backward c hr p hp,
    ENNReal.toReal_mul,← Lp.norm_def]

private theorem square_factor (s : ℝ) (hs : 0 ≤ s) :
    (ENNReal.ofReal (s^4)^((1/(2 : ℝ≥0∞)).toReal)).toReal=s^2 := by
  rw [← ENNReal.toReal_rpow,ENNReal.toReal_ofReal (pow_nonneg hs 4)]
  norm_num only [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast_mul hs 4 (1/2)]
  norm_num

private theorem fourth_factor (s : ℝ) (hs : 0 ≤ s) :
    (ENNReal.ofReal (s^4)^((1/(4 : ℝ≥0∞)).toReal)).toReal=s := by
  rw [← ENNReal.toReal_rpow,ENNReal.toReal_ofReal (pow_nonneg hs 4)]
  norm_num only [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast_mul hs 4 (1/4)]
  norm_num

theorem norm_pull_two (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp V 2 (domainMeasure (ball c r))) : ‖pull c hr 2 q‖=r⁻¹^2*‖q‖ := by
  simpa only [square_factor r⁻¹ (inv_nonneg.mpr hr.le)] using norm_pull c hr 2 (by norm_num) q

theorem norm_pull_four (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp V 4 (domainMeasure (ball c r))) : ‖pull c hr 4 q‖=r⁻¹*‖q‖ := by
  simpa only [fourth_factor r⁻¹ (inv_nonneg.mpr hr.le)] using norm_pull c hr 4 (by norm_num) q

theorem norm_push_two (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp V 2 (domainMeasure (ball (0 : Domain) 1))) : ‖push c hr 2 q‖=r^2*‖q‖ := by
  simpa only [square_factor r hr.le] using norm_push c hr 2 (by norm_num) q

theorem norm_push_four (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp V 4 (domainMeasure (ball (0 : Domain) 1))) : ‖push c hr 4 q‖=r*‖q‖ := by
  simpa only [fourth_factor r hr.le] using norm_push c hr 4 (by norm_num) q

end
end YangMillsUniqueness.Spatial.AffineBallLp
