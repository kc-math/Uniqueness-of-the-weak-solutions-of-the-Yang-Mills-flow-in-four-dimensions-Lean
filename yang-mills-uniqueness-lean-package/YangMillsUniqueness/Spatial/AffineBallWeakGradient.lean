import YangMillsUniqueness.Spatial.AffineBallMeasure
import YangMillsUniqueness.Spatial.WeakLinearCoulombAlignment

/-!
# Actual weak gradients under affine ball transport

Transformed compact smooth tests and the genuine restricted Jacobian
identities transport the distributional equation in both directions.
The integrability requirements in WeakGradient are transported as well.
No extension across the boundary or smoothness of the original field
is assumed.
-/

namespace YangMillsUniqueness.Spatial.AffineBallWeakGradient
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment AffineBallLp
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {rank : ℕ}

theorem contDiff_forward (c : Domain) (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (forward c r) :=
  contDiff_const.add (contDiff_id.const_smul r)

theorem contDiff_backward (c : Domain) (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (backward c r) :=
  (contDiff_id.sub contDiff_const).const_smul r⁻¹

theorem testDerivative_comp_forward {φ : Domain → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (c : Domain) (r : ℝ) (y : Domain) (i : Fin 4) :
    testDerivative (φ ∘ forward c r) y i = r * testDerivative φ (forward c r y) i := by
  have hd : HasFDerivAt (forward c r) (r • ContinuousLinearMap.id ℝ Domain) y := by
    convert ((hasFDerivAt_id y).const_smul r).const_add c using 1; rfl
  have hc := ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp y hd
  rw [testDerivative,hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul,testDerivative]

theorem testDerivative_comp_backward {φ : Domain → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (c : Domain) (r : ℝ) (x : Domain) (i : Fin 4) :
    testDerivative (φ ∘ backward c r) x i = r⁻¹ * testDerivative φ (backward c r x) i := by
  have hd : HasFDerivAt (backward c r) (r⁻¹ • ContinuousLinearMap.id ℝ Domain) x := by
    convert ((hasFDerivAt_id x).sub_const c).const_smul r⁻¹ using 1; rfl
  have hc := ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp x hd
  rw [testDerivative,hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul,testDerivative]

theorem weakGradient_forward (c : Domain) {r : ℝ} (hr : 0 < r)
    {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    (hw : WeakGradient (ball c r) q D) :
    WeakGradient (ball (0 : Domain) 1) (q ∘ forward c r)
      (fun y => r • D (forward c r y)) := by
  intro φ hφ hs hinside i
  let ψ : Domain → ℝ := φ ∘ backward c r
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (contDiff_backward c r)
  have hsψ : HasCompactSupport ψ := hs.comp_homeomorph (homeomorph c hr).symm
  have hsub : tsupport ψ ⊆ backward c r ⁻¹' tsupport φ := by
    apply closure_minimal
    · intro x hx
      exact subset_tsupport φ hx
    · exact (isClosed_tsupport φ).preimage (continuous_backward c r)
  have hψinside : tsupport ψ ⊆ ball c r := by
    intro x hx
    exact (backward_mem_ball c hr x).mp (hinside (hsub hx))
  obtain ⟨hFi,hGi,hFG⟩ := hw ψ hψ hsψ hψinside i
  let F : Domain → MatrixFiber rank := fun x => testDerivative ψ x i • q x
  let H : Domain → MatrixFiber rank := fun x => ψ x • D x i
  have hFpull : (fun y => testDerivative φ y i • q (forward c r y)) =
      fun y => r • F (forward c r y) := by
    funext y
    simp only [F,ψ,testDerivative_comp_backward hφ,backward_forward c hr,
      smul_smul,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
  have hHpull : (fun y => φ y • (r • D (forward c r y)) i) =
      fun y => r • H (forward c r y) := by
    funext y
    simp only [H,ψ,Function.comp_apply,backward_forward c hr,PiLp.smul_apply]
    exact smul_comm _ _ _
  have hFi' := (integrable_comp_forward c hr (f := F) hFi).fun_smul r
  have hGi' := (integrable_comp_forward c hr (f := H) hGi).fun_smul r
  simp only [Function.comp_apply] at hFi' hGi'
  rw [← hFpull] at hFi'
  rw [← hHpull] at hGi'
  refine ⟨hFi',hGi',?_⟩
  change (∫ y, testDerivative φ y i • q (forward c r y) ∂domainMeasure (ball (0 : Domain) 1)) =
    -(∫ y, φ y • (r • D (forward c r y)) i ∂domainMeasure (ball (0 : Domain) 1))
  change (∫ x, F x ∂domainMeasure (ball c r)) = -(∫ x, H x ∂domainMeasure (ball c r)) at hFG
  rw [hFpull,hHpull,integral_smul,integral_smul,integral_forward c hr,integral_forward c hr,
    hFG,smul_neg,smul_neg]

theorem weakGradient_backward (c : Domain) {r : ℝ} (hr : 0 < r)
    {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    (hw : WeakGradient (ball (0 : Domain) 1) q D) :
    WeakGradient (ball c r) (q ∘ backward c r)
      (fun x => r⁻¹ • D (backward c r x)) := by
  intro φ hφ hs hinside i
  let ψ : Domain → ℝ := φ ∘ forward c r
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (contDiff_forward c r)
  have hsψ : HasCompactSupport ψ := hs.comp_homeomorph (homeomorph c hr)
  have hsub : tsupport ψ ⊆ forward c r ⁻¹' tsupport φ := by
    apply closure_minimal
    · intro y hy
      exact subset_tsupport φ hy
    · exact (isClosed_tsupport φ).preimage (continuous_forward c r)
  have hψinside : tsupport ψ ⊆ ball (0 : Domain) 1 := by
    intro y hy
    exact (forward_mem_ball c hr y).mp (hinside (hsub hy))
  obtain ⟨hFi,hGi,hFG⟩ := hw ψ hψ hsψ hψinside i
  let F : Domain → MatrixFiber rank := fun y => testDerivative ψ y i • q y
  let H : Domain → MatrixFiber rank := fun y => ψ y • D y i
  have hFpull : (fun x => testDerivative φ x i • q (backward c r x)) =
      fun x => r⁻¹ • F (backward c r x) := by
    funext x
    simp only [F,ψ,testDerivative_comp_forward hφ,forward_backward c hr,
      smul_smul,← mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
  have hHpull : (fun x => φ x • (r⁻¹ • D (backward c r x)) i) =
      fun x => r⁻¹ • H (backward c r x) := by
    funext x
    simp only [H,ψ,Function.comp_apply,forward_backward c hr,PiLp.smul_apply]
    exact smul_comm _ _ _
  have hFi' := (integrable_comp_backward c hr (f := F) hFi).fun_smul r⁻¹
  have hGi' := (integrable_comp_backward c hr (f := H) hGi).fun_smul r⁻¹
  simp only [Function.comp_apply] at hFi' hGi'
  rw [← hFpull] at hFi'
  rw [← hHpull] at hGi'
  refine ⟨hFi',hGi',?_⟩
  change (∫ x, testDerivative φ x i • q (backward c r x) ∂domainMeasure (ball c r)) =
    -(∫ x, φ x • (r⁻¹ • D (backward c r x)) i ∂domainMeasure (ball c r))
  change (∫ y, F y ∂domainMeasure (ball (0 : Domain) 1)) =
    -(∫ y, H y ∂domainMeasure (ball (0 : Domain) 1)) at hFG
  rw [hFpull,hHpull,integral_smul,integral_smul,integral_backward c hr,integral_backward c hr,
    hFG,smul_neg,smul_neg]

/-- Scalar multiplication of the same actual distributional derivative. -/
theorem weakGradient_const_smul {U : Set Domain} {q : Domain → MatrixFiber rank}
    {D : Domain → CoefficientFiber rank} (hw : WeakGradient U q D) (s : ℝ) :
    WeakGradient U (fun x => s • q x) (fun x => s • D x) := by
  exact hw.map U (s • ContinuousLinearMap.id ℝ (MatrixFiber rank))

end
end YangMillsUniqueness.Spatial.AffineBallWeakGradient
