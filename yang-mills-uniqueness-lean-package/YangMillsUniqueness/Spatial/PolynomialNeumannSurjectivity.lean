import YangMillsUniqueness.Spatial.PolynomialNeumannFiniteDegree
import YangMillsUniqueness.Spatial.PolynomialNeumannKernel

/-!
# Polynomial Neumann Laplacian surjectivity on an actual Euclidean ball

The proved scalar Green energy identifies the constant-forcing kernel.
Finite-dimensional algebra gives every polynomial forcing modulo a
constant. The actual zero-flux integral compatibility removes that
constant exactly when the prescribed polynomial has zero ball integral.
No boundary regularity or polynomial surjectivity is assumed.
-/

namespace YangMillsUniqueness.Spatial.PolynomialNeumannSurjectivity
noncomputable section
open MeasureTheory Geometry Set Metric MvPolynomial
open PolynomialNeumannAlgebra PolynomialNeumannCalculus PolynomialNeumannLaplacian
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem exists_boundaryForcing {r : ℝ} (hr : 0 < r) (f : Poly (Fin 4))
    (hf : (∫ x in ball (0 : WeakCoulombAlignment.Domain) r, realize f x) = 0) :
    ∃ Q : Poly (Fin 4), coeff 0 Q = 0 ∧ Q.totalDegree ≤ f.totalDegree ∧ boundaryForcing r Q = f := by
  obtain ⟨Q,hQ,hd,c,hc⟩ := PolynomialNeumannFiniteDegree.exists_forcing_modulo_constant r
    (fun Q hQ c hc => PolynomialNeumannKernel.kernel_mod_constants_eq_zero hr Q hQ c hc) f
  have he := PolynomialNeumannKernel.integral_laplacian_zero hr Q hQ
  change (∫ x in ball (0 : WeakCoulombAlignment.Domain) r, realize (boundaryForcing r Q) x) = 0 at he
  have hi : IntegrableOn (realize f) (ball (0 : WeakCoulombAlignment.Domain) r) volume :=
    ((contDiff_realize f).continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : WeakCoulombAlignment.Domain) r)).mono_set ball_subset_closedBall
  have hiC : IntegrableOn (fun _ : WeakCoulombAlignment.Domain => c) (ball 0 r) volume :=
    (continuous_const.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : WeakCoulombAlignment.Domain) r)).mono_set ball_subset_closedBall
  have hfun : realize (boundaryForcing r Q) = fun x => realize f x+c := by
    funext x
    rw [hc]
    simp only [realize, evaluate, map_add, eval_C]
  rw [hfun, integral_add hi hiC, hf, zero_add, setIntegral_const, smul_eq_mul] at he
  have hV : 0 < volume.real (ball (0 : WeakCoulombAlignment.Domain) r) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
  have hz : c = 0 := (mul_eq_zero.mp he).resolve_left hV.ne'
  exact ⟨Q,hQ,hd,by simpa only [hz,map_zero,add_zero] using hc⟩

theorem exists_neumann_polynomial {r : ℝ} (hr : 0 < r) (f : Poly (Fin 4))
    (hf : (∫ x in ball (0 : WeakCoulombAlignment.Domain) r, realize f x) = 0) :
    ∃ p : Poly (Fin 4),
      p.totalDegree ≤ f.totalDegree+2 ∧ laplacian p = f ∧
      ∀ x : WeakCoulombAlignment.Domain, ‖x‖ = r → fderiv ℝ (realize p) x (r⁻¹ • x) = 0 := by
  obtain ⟨Q,hQ,hd,hF⟩ := exists_boundaryForcing hr f hf
  refine ⟨boundaryPrimitive r Q, (totalDegree_boundaryPrimitive_le r Q).trans (Nat.add_le_add_right hd 2), hF, ?_⟩
  exact boundaryPrimitive_normal_zero r Q hQ

def average (r : ℝ) (p : Poly (Fin 4)) : ℝ :=
  (volume.real (ball (0 : WeakCoulombAlignment.Domain) r))⁻¹ *
    ∫ x in ball (0 : WeakCoulombAlignment.Domain) r, realize p x

def normalize (r : ℝ) (p : Poly (Fin 4)) : Poly (Fin 4) := p-C (average r p)

theorem realize_normalize (r : ℝ) (p : Poly (Fin 4)) :
    realize (normalize r p) = fun x => realize p x-average r p := by
  funext x
  simp only [normalize, realize, evaluate, map_sub, eval_C]

theorem totalDegree_normalize_le (r : ℝ) (p : Poly (Fin 4)) :
    (normalize r p).totalDegree ≤ p.totalDegree := by
  rw [normalize, sub_eq_add_neg, ← map_neg C]
  exact (totalDegree_add _ _).trans (max_le le_rfl ((totalDegree_C _).le.trans (Nat.zero_le _)))

theorem laplacian_normalize (r : ℝ) (p : Poly (Fin 4)) : laplacian (normalize r p) = laplacian p := by
  rw [normalize, map_sub]
  have hc : laplacian (C (average r p) : Poly (Fin 4)) = 0 := by
    rw [laplacian_apply]
    simp only [pderiv_C, map_zero, Finset.sum_const_zero]
  rw [hc,sub_zero]

theorem integral_normalize_zero {r : ℝ} (hr : 0 < r) (p : Poly (Fin 4)) :
    (∫ x in ball (0 : WeakCoulombAlignment.Domain) r, realize (normalize r p) x) = 0 := by
  have hi : IntegrableOn (realize p) (ball (0 : WeakCoulombAlignment.Domain) r) volume :=
    ((contDiff_realize p).continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : WeakCoulombAlignment.Domain) r)).mono_set ball_subset_closedBall
  have hiC : IntegrableOn (fun _ : WeakCoulombAlignment.Domain => average r p) (ball 0 r) volume :=
    (continuous_const.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : WeakCoulombAlignment.Domain) r)).mono_set ball_subset_closedBall
  have hV : 0 < volume.real (ball (0 : WeakCoulombAlignment.Domain) r) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
  rw [realize_normalize, integral_sub hi hiC, setIntegral_const, smul_eq_mul, average,
    ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul, sub_self]

theorem fderiv_normalize (r : ℝ) (p : Poly (Fin 4)) (x : WeakCoulombAlignment.Domain) :
    fderiv ℝ (realize (normalize r p)) x = fderiv ℝ (realize p) x := by
  rw [realize_normalize, fderiv_fun_sub ((contDiff_realize p).differentiable (by simp) x) (differentiableAt_const _)]
  have hc : fderiv ℝ (fun _ : WeakCoulombAlignment.Domain => average r p) x = 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) (average r p) x).fderiv
  exact (congrArg (fun L : WeakCoulombAlignment.Domain →L[ℝ] ℝ => fderiv ℝ (realize p) x-L) hc).trans (sub_zero _)

theorem exists_meanZero_neumann_polynomial {r : ℝ} (hr : 0 < r) (f : Poly (Fin 4))
    (hf : (∫ x in ball (0 : WeakCoulombAlignment.Domain) r, realize f x) = 0) :
    ∃ p : Poly (Fin 4), p.totalDegree ≤ f.totalDegree+2 ∧ laplacian p = f ∧
      (∀ x : WeakCoulombAlignment.Domain, ‖x‖ = r → fderiv ℝ (realize p) x (r⁻¹ • x) = 0) ∧
      (∫ x in ball (0 : WeakCoulombAlignment.Domain) r, realize p x) = 0 := by
  obtain ⟨p,hd,hΔ,hν⟩ := exists_neumann_polynomial hr f hf
  refine ⟨normalize r p, (totalDegree_normalize_le r p).trans hd, (laplacian_normalize r p).trans hΔ, ?_, integral_normalize_zero hr p⟩
  intro x hx
  rw [fderiv_normalize]
  exact hν x hx

end
end YangMillsUniqueness.Spatial.PolynomialNeumannSurjectivity
