import YangMillsUniqueness.Spatial.ThirdSobolevAlgebra
import YangMillsUniqueness.Spatial.ThirdSobolevProductWeakSeries

/-!
# The actual W2,3 exponential is the pointwise matrix exponential

The bounded graph multiplication realizes actual matrix powers. The
constructed Banach-algebra exponential series converges in the actual
W2,3 graph and hence in L3. Its pointwise subsequential limit is the fibre
exponential. Thus the analytic map retains the literal original potential.
-/

namespace YangMillsUniqueness.Spatial.ThirdSobolevExponentialPointwise
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph ThirdSobolevAlgebra
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

theorem power_ae (u : ThirdSobolevAlgebra.Space rank c r) (n : ℕ) :
    value (ball c r) (power (rank := rank) (r := r) c hr u n) =ᵐ[domainMeasure (ball c r)]
      fun x => (value (ball c r) u x)^n := by
  induction n with
  | zero => simpa only [power_zero,pow_zero] using unit_ae (rank := rank) c (r := r)
  | succ n ih =>
    rw [power_succ]
    filter_upwards [ThirdSobolevProductWeak.product_value_ae c hr (power c hr u n) u,ih]
      with x hp hx
    rw [hp,hx,pow_succ]

theorem exponential_ae (u : ThirdSobolevAlgebra.Space rank c r) :
    value (ball c r) (exponential (rank := rank) (r := r) c hr u) =ᵐ[domainMeasure (ball c r)]
      fun x => NormedSpace.exp (value (ball c r) u x) := by
  let a : ℕ → Lp (MatrixFiber rank) 3 (domainMeasure (ball c r)) := fun n =>
    value (ball c r) (∑ k ∈ Finset.range n, ((k.factorial : ℝ)⁻¹) • power c hr u k)
  have hlim : Tendsto a atTop (𝓝 (value (ball c r) (exponential c hr u))) :=
    ((value (ball c r)).continuous.tendsto _).comp (exponential_hasSum c hr u).tendsto_sum_nat
  have ha (n : ℕ) : a n =ᵐ[domainMeasure (ball c r)] fun x =>
      ∑ k ∈ Finset.range n, ((k.factorial : ℝ)⁻¹) • (value (ball c r) u x)^k := by
    have hterm (k : ℕ) : (((k.factorial : ℝ)⁻¹) • value (ball c r) (power c hr u k) :
        Lp (MatrixFiber rank) 3 (domainMeasure (ball c r))) =ᵐ[domainMeasure (ball c r)]
        fun x => ((k.factorial : ℝ)⁻¹) • (value (ball c r) u x)^k := by
      filter_upwards [Lp.coeFn_smul ((k.factorial : ℝ)⁻¹) (value (ball c r) (power c hr u k)),
        power_ae c hr u k] with x hs hp
      exact hs.trans (congrArg (((k.factorial : ℝ)⁻¹) • ·) hp)
    change value (ball c r) (∑ k ∈ Finset.range n, ((k.factorial : ℝ)⁻¹) • power c hr u k) =ᵐ[_] _
    simp only [map_sum,map_smul]
    filter_upwards [HilbertArrayLp.lp_sum_ae (domainMeasure (ball c r)) 3 (Finset.range n)
        (fun k => ((k.factorial : ℝ)⁻¹) • value (ball c r) (power c hr u k)),
      ae_all_iff.mpr hterm] with x hs hk
    exact hs.trans (Finset.sum_congr rfl fun k _ => hk k)
  exact ThirdSobolevProductWeakSeries.ae_exp_of_partial_sums_tendsto
    (value (ball c r) u) (value (ball c r) (exponential c hr u)) a ha hlim

end
end YangMillsUniqueness.Spatial.ThirdSobolevExponentialPointwise
