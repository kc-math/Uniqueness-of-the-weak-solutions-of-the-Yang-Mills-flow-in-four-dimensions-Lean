import YangMillsUniqueness.Spatial.MatrixPolynomialBallDensity
import YangMillsUniqueness.Spatial.PolynomialNeumannSurjectivity
import YangMillsUniqueness.Spatial.SmoothNeumannHessianEstimate

/-!
# Actual smooth matrix Neumann solutions for polynomial forcing

Scalar polynomial Neumann surjectivity is applied in the actual finite
orthonormal matrix basis. Genuine Frechet differentiation commutes with
this finite expansion. The resulting mean-zero smooth matrix potential
has the prescribed actual Laplacian and zero sphere normal derivative.
-/

namespace YangMillsUniqueness.Spatial.MatrixPolynomialNeumann
noncomputable section
open MeasureTheory Geometry Set Metric Filter MvPolynomial
open WeakCoulombAlignment PolynomialNeumannAlgebra PolynomialNeumannCalculus
open MatrixPolynomialBallDensity CompactSupportHodge
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable (rank : ℕ)

theorem fderiv_realizeFamily (p : Index rank → Poly (Fin 4)) (x : Domain) :
    fderiv ℝ (realizeFamily rank p) x = ∑ k : Index rank,
      (fderiv ℝ (realize (p k)) x).smulRight (basis rank k) := by
  have h (k : Index rank) : HasFDerivAt (fun y => realize (p k) y • basis rank k)
      ((fderiv ℝ (realize (p k)) x).smulRight (basis rank k)) x :=
    ((contDiff_realize (p k)).differentiable (by simp) x).hasFDerivAt.smul_const (basis rank k)
  have hs := (HasFDerivAt.sum (u := Finset.univ) (fun k _ => h k)).fderiv
  have hfun : (∑ k : Index rank, fun y => realize (p k) y • basis rank k) = realizeFamily rank p := by
    funext y
    simp only [Finset.sum_apply, realizeFamily]
  rw [hfun] at hs
  exact hs

theorem coordDeriv_realizeFamily (p : Index rank → Poly (Fin 4)) (i : Fin 4) (x : Domain) :
    coordDeriv (realizeFamily rank p) i x =
      realizeFamily rank (fun k => pderiv i (p k)) x := by
  rw [coordDeriv, fderiv_realizeFamily, sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [ContinuousLinearMap.smulRight_apply, EuclideanSpace.basisFun_apply]
  exact congrArg (fun t : ℝ => t • basis rank k)
    (PolynomialNeumannLaplacian.testDerivative_realize (p k) x i)

theorem laplacian_realizeFamily (p : Index rank → Poly (Fin 4)) (x : Domain) :
    SmoothNeumannHessianEstimate.laplacian (realizeFamily rank p) x =
      realizeFamily rank (fun k => PolynomialNeumannLaplacian.laplacian (p k)) x := by
  have he (i : Fin 4) : coordDeriv (realizeFamily rank p) i =
      realizeFamily rank (fun k => pderiv i (p k)) := funext fun y => coordDeriv_realizeFamily rank p i y
  change (∑ i : Fin 4, coordDeriv (coordDeriv (realizeFamily rank p) i) i x) = _
  simp_rw [he, coordDeriv_realizeFamily]
  simp only [realizeFamily, PolynomialNeumannLaplacian.laplacian_apply, realize, evaluate,
    map_sum, Finset.sum_smul]
  exact Finset.sum_comm

theorem sum_coordDeriv_eq_fderiv (u : Domain → MatrixFiber rank) (x : Domain) :
    (∑ i : Fin 4, x i • coordDeriv u i x) = fderiv ℝ u x x := by
  have hx : (∑ i : Fin 4, x i • EuclideanSpace.basisFun (Fin 4) ℝ i) = x := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr' x
  calc
    _ = ∑ i : Fin 4, fderiv ℝ u x (x i • EuclideanSpace.basisFun (Fin 4) ℝ i) :=
      Finset.sum_congr rfl fun i _ => (map_smul (fderiv ℝ u x) (x i) _).symm
    _ = fderiv ℝ u x (∑ i : Fin 4, x i • EuclideanSpace.basisFun (Fin 4) ℝ i) :=
      (map_sum (fderiv ℝ u x) _ _).symm
    _ = _ := congrArg (fderiv ℝ u x) hx

theorem normal_realizeFamily_zero {r : ℝ} (hr : 0 < r) (p : Index rank → Poly (Fin 4))
    (hp : ∀ k, ∀ x : Domain, ‖x‖ = r → fderiv ℝ (realize (p k)) x (r⁻¹ • x) = 0) :
    ∀ x ∈ sphere (0 : Domain) r, (∑ i : Fin 4, (x-0) i • coordDeriv (realizeFamily rank p) i x) = 0 := by
  intro x hx
  have hnorm : ‖x‖ = r := by simpa only [mem_sphere, dist_zero_right] using hx
  have hn : fderiv ℝ (realizeFamily rank p) x (r⁻¹ • x) = 0 := by
    rw [fderiv_realizeFamily, sum_apply]
    simp only [ContinuousLinearMap.smulRight_apply, hp _ x hnorm, zero_smul, Finset.sum_const_zero]
  simp only [sub_zero]
  rw [sum_coordDeriv_eq_fderiv]
  calc
    _ = fderiv ℝ (realizeFamily rank p) x (r • (r⁻¹ • x)) := by
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    _ = r • fderiv ℝ (realizeFamily rank p) x (r⁻¹ • x) := map_smul _ _ _
    _ = 0 := by rw [hn,smul_zero]

theorem integral_realizeFamily_zero {r : ℝ} (p : Index rank → Poly (Fin 4))
    (hp : ∀ k, (∫ x in ball (0 : Domain) r, realize (p k) x) = 0) :
    (∫ x in ball (0 : Domain) r, realizeFamily rank p x) = 0 := by
  have hi (k : Index rank) : IntegrableOn (fun x => realize (p k) x • basis rank k) (ball (0 : Domain) r) volume :=
    (((contDiff_realize (p k)).continuous.smul continuous_const).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Domain) r)).mono_set ball_subset_closedBall
  rw [show realizeFamily rank p = (fun x => ∑ k : Index rank, realize (p k) x • basis rank k) from rfl]
  rw [integral_finsetSum Finset.univ (fun k _ => hi k)]
  simp only [integral_smul_const, hp, zero_smul, Finset.sum_const_zero]

theorem exists_meanZero_neumann_family {r : ℝ} (hr : 0 < r)
    (f : Index rank → Poly (Fin 4))
    (hf : ∀ k, (∫ x in ball (0 : Domain) r, realize (f k) x) = 0) :
    ∃ p : Index rank → Poly (Fin 4),
      ContDiff ℝ (⊤ : ℕ∞) (realizeFamily rank p) ∧
      (∀ x : Domain, SmoothNeumannHessianEstimate.laplacian (realizeFamily rank p) x = realizeFamily rank f x) ∧
      (∀ x ∈ sphere (0 : Domain) r, (∑ i : Fin 4, (x-0) i • coordDeriv (realizeFamily rank p) i x) = 0) ∧
      (∫ x in ball (0 : Domain) r, realizeFamily rank p x) = 0 := by
  have he (k : Index rank) := PolynomialNeumannSurjectivity.exists_meanZero_neumann_polynomial hr (f k) (hf k)
  choose p hpdeg hpΔ hpν hpmean using he
  refine ⟨p,contDiff_realizeFamily rank p, ?_, normal_realizeFamily_zero rank hr p hpν,
    integral_realizeFamily_zero rank p hpmean⟩
  intro x
  rw [laplacian_realizeFamily]
  exact congrArg (fun g : Index rank → Poly (Fin 4) => realizeFamily rank g x) (funext hpΔ)

end
end YangMillsUniqueness.Spatial.MatrixPolynomialNeumann
