import YangMillsUniqueness.Spatial.AffineBallWeakGradientLp
import YangMillsUniqueness.Spatial.WeakCoulombSubtraction

/-!
# Full weak normal Coulomb transport between actual affine balls

Every H1 potential test on the target ball pulls back to a genuine H1
test on the unit ball. The actual weak gradient and restricted Jacobian
give the exact r² pairing factor. Consequently both co-closedness and
the full zero-normal boundary condition transport together. No trace
hypothesis or restriction to compact tests is introduced.
-/

namespace YangMillsUniqueness.Spatial.AffineBallCoulomb
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment AffineBallLp AffineBallWeakGradient
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem sobolevTest_forward (c : Domain) {r : ℝ} (hr : 0 < r)
    {ψ : Domain → MatrixFiber rank} {Dψ : Domain → CoefficientFiber rank}
    (hψ : SobolevTest (ball c r) ψ Dψ) :
    SobolevTest (ball (0 : Domain) 1) (ψ ∘ forward c r)
      (fun y => r • Dψ (forward c r y)) where
  function_memLp := memLp_comp_forward c hr hψ.function_memLp
  gradient_memLp := (memLp_comp_forward c hr hψ.gradient_memLp).const_smul r
  weak_gradient := weakGradient_forward c hr hψ.weak_gradient

/-- The exact scaling of the complete normal-Coulomb test pairing. -/
theorem integral_pairing_backward (c : Domain) {r : ℝ} (hr : 0 < r)
    (a Dψ : Domain → CoefficientFiber rank) :
    (∫ x, inner ℝ (r⁻¹ • a (backward c r x)) (Dψ x) ∂domainMeasure (ball c r)) =
      r^2 * (∫ y, inner ℝ (a y) (r • Dψ (forward c r y))
        ∂domainMeasure (ball (0 : Domain) 1)) := by
  let g : Domain → ℝ := fun y => inner ℝ (a y) (r • Dψ (forward c r y))
  have he : (fun x => inner ℝ (r⁻¹ • a (backward c r x)) (Dψ x)) =
      fun x => r⁻¹^2 * g (backward c r x) := by
    funext x
    simp only [g,forward_backward c hr,real_inner_smul_left,real_inner_smul_right]
    field_simp [hr.ne']
  have hf : r⁻¹^2 * r^4 = r^2 := by field_simp [hr.ne']
  rw [he,integral_const_mul,integral_backward c hr,smul_eq_mul,← mul_assoc,hf]

theorem weakNormalCoulomb_backward (c : Domain) {r : ℝ} (hr : 0 < r)
    {a : Domain → CoefficientFiber rank}
    (ha : WeakNormalCoulomb (ball (0 : Domain) 1) a) :
    WeakNormalCoulomb (ball c r) (fun x => r⁻¹ • a (backward c r x)) := by
  intro ψ Dψ hψ hi
  let f : Domain → ℝ := fun x => inner ℝ (r⁻¹ • a (backward c r x)) (Dψ x)
  let g : Domain → ℝ := fun y => inner ℝ (a y) (r • Dψ (forward c r y))
  have he : g = fun y => r^2 * f (forward c r y) := by
    funext y
    simp only [f,g,backward_forward c hr,real_inner_smul_left,real_inner_smul_right]
    field_simp [hr.ne']
  have hg : Integrable g (domainMeasure (ball (0 : Domain) 1)) := by
    have h := (integrable_comp_forward c hr (f := f) hi).fun_smul (r^2)
    change Integrable (fun y => r^2 * f (forward c r y)) (domainMeasure (ball (0 : Domain) 1)) at h
    rw [← he] at h
    exact h
  have hz : (∫ y, g y ∂domainMeasure (ball (0 : Domain) 1)) = 0 :=
    ha (ψ ∘ forward c r) (fun y => r • Dψ (forward c r y)) (sobolevTest_forward c hr hψ) hg
  exact (integral_pairing_backward c hr a Dψ).trans (by rw [hz,mul_zero])

/-- The actual L4 pushforward class retains the complete weak normal
Coulomb condition, with the critical connection factor r⁻¹. -/
theorem weakNormalCoulomb_push (c : Domain) {r : ℝ} (hr : 0 < r)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball (0 : Domain) 1)))
    (ha : WeakNormalCoulomb (ball (0 : Domain) 1) a) :
    WeakNormalCoulomb (ball c r)
      (r⁻¹ • push c hr 4 a : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))) := by
  apply WeakCoulombSubtraction.weakNormalCoulomb_congr (weakNormalCoulomb_backward c hr ha)
  filter_upwards [push_ae c hr 4 a,Lp.coeFn_smul r⁻¹ (push c hr 4 a)] with x hp hs
  rw [hs]
  change r⁻¹ • a (backward c r x) = r⁻¹ • push c hr 4 a x
  rw [hp]

end
end YangMillsUniqueness.Spatial.AffineBallCoulomb
