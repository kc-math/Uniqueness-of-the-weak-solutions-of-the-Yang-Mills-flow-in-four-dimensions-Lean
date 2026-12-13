import YangMillsUniqueness.Spatial.AffineBallWeakGradient
import YangMillsUniqueness.Spatial.AffineBallLp

/-!
# Actual L2 classes retain the transported distributional gradients

These are the literal pull/push classes from the affine Jacobian
construction, including the scalar factors for connections and Hessian
rows. Almost-everywhere identification links them to the raw theorem.
-/

namespace YangMillsUniqueness.Spatial.AffineBallWeakGradient
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment AffineBallLp
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem weakGradient_pull (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) :
    WeakGradient (ball (0 : Domain) 1) (pull c hr 2 q)
      (r • pull c hr 2 D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) 1))) := by
  apply SmoothWeakGradient.weakGradient_congr (weakGradient_forward c hr hw)
  · exact (pull_ae c hr 2 q).symm
  · filter_upwards [pull_ae c hr 2 D,Lp.coeFn_smul r (pull c hr 2 D)] with y hD hs
    rw [hs]
    change r • D (forward c r y) = r • pull c hr 2 D y
    rw [hD]

theorem weakGradient_push (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball (0 : Domain) 1)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) 1)))
    (hw : WeakGradient (ball (0 : Domain) 1) q D) :
    WeakGradient (ball c r) (push c hr 2 q)
      (r⁻¹ • push c hr 2 D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) := by
  apply SmoothWeakGradient.weakGradient_congr (weakGradient_backward c hr hw)
  · exact (push_ae c hr 2 q).symm
  · filter_upwards [push_ae c hr 2 D,Lp.coeFn_smul r⁻¹ (push c hr 2 D)] with x hD hs
    rw [hs]
    change r⁻¹ • D (backward c r x) = r⁻¹ • push c hr 2 D x
    rw [hD]

theorem weakGradient_pull_scaled (c : Domain) {r : ℝ} (hr : 0 < r) (α : ℝ)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) :
    WeakGradient (ball (0 : Domain) 1)
      (α • pull c hr 2 q : Lp (MatrixFiber rank) 2 (domainMeasure (ball (0 : Domain) 1)))
      ((α*r) • pull c hr 2 D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) 1))) := by
  apply SmoothWeakGradient.weakGradient_congr
    (weakGradient_const_smul (weakGradient_forward c hr hw) α)
  · filter_upwards [pull_ae c hr 2 q,Lp.coeFn_smul α (pull c hr 2 q)] with y hq hs
    change α • q (forward c r y) = (α • pull c hr 2 q) y
    rw [hs]
    change α • q (forward c r y) = α • pull c hr 2 q y
    rw [hq]
  · filter_upwards [pull_ae c hr 2 D,Lp.coeFn_smul (α*r) (pull c hr 2 D)] with y hD hs
    rw [hs]
    change α • (r • D (forward c r y)) = (α*r) • pull c hr 2 D y
    rw [hD,smul_smul]

theorem weakGradient_push_scaled (c : Domain) {r : ℝ} (hr : 0 < r) (α : ℝ)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball (0 : Domain) 1)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) 1)))
    (hw : WeakGradient (ball (0 : Domain) 1) q D) :
    WeakGradient (ball c r)
      (α • push c hr 2 q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
      ((α*r⁻¹) • push c hr 2 D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) := by
  apply SmoothWeakGradient.weakGradient_congr
    (weakGradient_const_smul (weakGradient_backward c hr hw) α)
  · filter_upwards [push_ae c hr 2 q,Lp.coeFn_smul α (push c hr 2 q)] with x hq hs
    change α • q (backward c r x) = (α • push c hr 2 q) x
    rw [hs]
    change α • q (backward c r x) = α • push c hr 2 q x
    rw [hq]
  · filter_upwards [push_ae c hr 2 D,Lp.coeFn_smul (α*r⁻¹) (push c hr 2 D)] with x hD hs
    rw [hs]
    change α • (r⁻¹ • D (backward c r x)) = (α*r⁻¹) • push c hr 2 D x
    rw [hD,smul_smul]

end
end YangMillsUniqueness.Spatial.AffineBallWeakGradient
