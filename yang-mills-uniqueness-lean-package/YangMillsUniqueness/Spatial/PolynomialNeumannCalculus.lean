import YangMillsUniqueness.Spatial.PolynomialNeumannAlgebra
import YangMillsUniqueness.Spatial.WeakCoulombAlignment
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Actual derivatives of polynomial Neumann potentials

Polynomial evaluation along continuous linear coordinates is genuinely
C-infinity. Its actual Frechet derivative is the sum of the formal partial
derivatives times those coordinate functionals. The algebraic radial
antiderivative therefore gives actual smooth functions with zero normal
derivative on the Euclidean sphere, not merely a formal polynomial identity.
Polynomial Neumann Laplacian surjectivity remains separate.
-/

namespace YangMillsUniqueness.Spatial.PolynomialNeumannCalculus

noncomputable section
open MvPolynomial Geometry
open PolynomialNeumannAlgebra
open scoped BigOperators ContDiff
set_option maxHeartbeats 1000000

variable {σ E : Type*} [Fintype σ] [NormedAddCommGroup E] [NormedSpace ℝ E]

def evaluate (L : σ → E →L[ℝ] ℝ) (p : Poly σ) (x : E) : ℝ :=
  MvPolynomial.eval (fun i => L i x) p

omit [Fintype σ] in
theorem evaluate_C (L : σ → E →L[ℝ] ℝ) (c : ℝ) : evaluate L (C c) = fun _ => c := by
  funext x
  simp only [evaluate, eval_C]

omit [Fintype σ] in
theorem evaluate_add (L : σ → E →L[ℝ] ℝ) (p q : Poly σ) :
    evaluate L (p+q) = evaluate L p + evaluate L q := by
  funext x
  exact map_add (MvPolynomial.eval (fun i => L i x)) p q

omit [Fintype σ] in
theorem evaluate_mul (L : σ → E →L[ℝ] ℝ) (p q : Poly σ) :
    evaluate L (p*q) = evaluate L p * evaluate L q := by
  funext x
  exact map_mul (MvPolynomial.eval (fun i => L i x)) p q

omit [Fintype σ] in
theorem evaluate_X (L : σ → E →L[ℝ] ℝ) (i : σ) : evaluate L (X i) = L i := by
  funext x
  simp only [evaluate, eval_X]

def differential (L : σ → E →L[ℝ] ℝ) (p : Poly σ) (x : E) : E →L[ℝ] ℝ :=
  ∑ i : σ, evaluate L (pderiv i p) x • L i

omit [Fintype σ] in
theorem contDiff_evaluate (L : σ → E →L[ℝ] ℝ) (p : Poly σ) :
    ContDiff ℝ (⊤ : ℕ∞) (evaluate L p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [evaluate_C]; exact contDiff_const
  | add p q hp hq => rw [evaluate_add]; exact hp.add hq
  | mul_X p i hp => rw [evaluate_mul, evaluate_X]; exact hp.mul (L i).contDiff

theorem differential_C (L : σ → E →L[ℝ] ℝ) (c : ℝ) (x : E) : differential L (C c) x = 0 := by
  simp only [differential, evaluate, pderiv_C, map_zero, zero_smul, Finset.sum_const_zero]

theorem differential_add (L : σ → E →L[ℝ] ℝ) (p q : Poly σ) (x : E) :
    differential L (p+q) x = differential L p x + differential L q x := by
  simp only [differential, evaluate, map_add, add_smul, Finset.sum_add_distrib]

theorem differential_X (L : σ → E →L[ℝ] ℝ) (i : σ) (x : E) : differential L (X i) x = L i := by
  classical
  simp [differential, evaluate, pderiv_X, Pi.single_apply]

theorem differential_mul (L : σ → E →L[ℝ] ℝ) (p q : Poly σ) (x : E) :
    differential L (p*q) x = evaluate L p x • differential L q x + evaluate L q x • differential L p x := by
  simp only [differential, evaluate, pderiv_mul, map_add, map_mul, add_smul,
    Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

theorem hasFDerivAt_evaluate (L : σ → E →L[ℝ] ℝ) (p : Poly σ) (x : E) :
    HasFDerivAt (evaluate L p) (differential L p x) x := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      rw [differential_C, evaluate_C]
      exact hasFDerivAt_const (𝕜 := ℝ) c x
  | add p q hp hq =>
      rw [differential_add, evaluate_add]
      exact hp.add hq
  | mul_X p i hp =>
      rw [differential_mul, differential_X, evaluate_mul, evaluate_X]
      exact hp.mul (L i).hasFDerivAt

theorem fderiv_radial (L : σ → E →L[ℝ] ℝ) (p : Poly σ) (x : E) :
    fderiv ℝ (evaluate L p) x x = evaluate L (euler p) x := by
  rw [(hasFDerivAt_evaluate L p x).fderiv]
  have he := congrArg (MvPolynomial.eval (fun i => L i x)) (euler_eq_sum p)
  simp only [map_sum, map_mul, eval_X] at he
  rw [evaluate, he]
  change (∑ i : σ, evaluate L (pderiv i p) x • L i) x = _
  simp only [sum_apply, smul_apply, smul_eq_mul, evaluate]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem boundaryPrimitive_radial_zero (L : σ → E →L[ℝ] ℝ) (r : ℝ) (Q : Poly σ)
    (hQ : coeff 0 Q = 0) (x : E) (hx : ∑ i : σ, (L i x)^2 = r^2) :
    fderiv ℝ (evaluate L (boundaryPrimitive r Q)) x x = 0 := by
  rw [fderiv_radial, evaluate, euler_eq_sum]
  simpa only [map_sum, map_mul, eval_X] using eval_euler_boundaryPrimitive r Q hQ (fun i => L i x) hx

def coordinates (i : Fin 4) : WeakCoulombAlignment.Domain →L[ℝ] ℝ :=
  PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i

def realize (p : Poly (Fin 4)) : WeakCoulombAlignment.Domain → ℝ := evaluate coordinates p

theorem contDiff_realize (p : Poly (Fin 4)) : ContDiff ℝ (⊤ : ℕ∞) (realize p) :=
  contDiff_evaluate coordinates p

theorem boundaryPrimitive_normal_zero (r : ℝ) (Q : Poly (Fin 4)) (hQ : coeff 0 Q = 0)
    (x : WeakCoulombAlignment.Domain) (hx : ‖x‖ = r) :
    fderiv ℝ (realize (boundaryPrimitive r Q)) x (r⁻¹ • x) = 0 := by
  have hn : ∑ i : Fin 4, (coordinates i x)^2 = r^2 := by
    have hs := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => ℝ) x
    simpa only [coordinates, PiLp.proj_apply, Real.norm_eq_abs, sq_abs, hx] using hs.symm
  have he := boundaryPrimitive_radial_zero coordinates r Q hQ x hn
  change fderiv ℝ (evaluate coordinates (boundaryPrimitive r Q)) x (r⁻¹ • x) = 0
  rw [map_smul, he, smul_zero]

end
end YangMillsUniqueness.Spatial.PolynomialNeumannCalculus
