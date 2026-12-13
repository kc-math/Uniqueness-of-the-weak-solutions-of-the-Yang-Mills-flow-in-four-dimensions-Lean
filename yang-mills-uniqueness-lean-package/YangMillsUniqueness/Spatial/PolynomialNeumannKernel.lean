import YangMillsUniqueness.Spatial.PolynomialNeumannLaplacian
import YangMillsUniqueness.Spatial.PolynomialBallIdentity
import YangMillsUniqueness.Geometry.BallFluxSign
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The actual polynomial Neumann kernel is trivial modulo constants

The scalar flux P*dP has zero sphere flux. Its actual divergence is the
gradient square plus P*Delta P. The proved divergence theorem therefore
forces every first derivative to vanish on the ball for harmonic data.
Continuity and polynomial identity on an interior box give the polynomial
kernel statement. Constant Laplacians vanish by the same flux theorem.
-/

namespace YangMillsUniqueness.Spatial.PolynomialNeumannKernel
noncomputable section
open MvPolynomial Geometry MeasureTheory Set Metric Filter
open PolynomialNeumannAlgebra PolynomialNeumannCalculus PolynomialNeumannLaplacian
open WeakCoulombAlignment
open scoped BigOperators ENNReal Topology
set_option maxHeartbeats 1500000

def gradientFlux (p : Poly (Fin 4)) (x : Domain) (i : Fin 4) : ℝ := realize (pderiv i p) x

theorem directional_realize (p : Poly (Fin 4)) (i : Fin 4) (x : Domain) :
    BallFluxSign.directional (realize p) i x = realize (pderiv i p) x := by
  rw [BallFluxSign.directional, BallFluxSign.e, EuclideanSpace.basisFun_apply]
  exact testDerivative_realize p x i

theorem divergence_gradientFlux (p : Poly (Fin 4)) (x : Domain) :
    BallFluxSign.divergence (gradientFlux p) x = realize (laplacian p) x := by
  simp only [BallFluxSign.divergence, gradientFlux, directional_realize]
  rw [laplacian_apply]
  exact (map_sum (MvPolynomial.eval (fun i => coordinates i x)) _ _).symm

theorem radialFlux_boundaryPrimitive_zero {r : ℝ} (Q : Poly (Fin 4)) (hQ : coeff 0 Q = 0)
    (x : Domain) (hx : x ∈ sphere (0 : Domain) r) :
    BallFluxSign.radialFlux 0 (gradientFlux (boundaryPrimitive r Q)) x = 0 := by
  have hr : ‖x‖ = r := by simpa only [mem_sphere, dist_zero_right] using hx
  have hn : ∑ i : Fin 4, (x i)^2 = r^2 := by
    have he := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => ℝ) x
    simpa only [Real.norm_eq_abs, sq_abs, hr] using he.symm
  simpa only [BallFluxSign.radialFlux, sub_zero, gradientFlux, realize, evaluate,
    coordinates, PiLp.proj_apply] using eval_euler_boundaryPrimitive r Q hQ (fun i => x i) hn

theorem integral_laplacian_zero {r : ℝ} (hr : 0 < r) (Q : Poly (Fin 4)) (hQ : coeff 0 Q = 0) :
    (∫ x in ball (0 : Domain) r, realize (laplacian (boundaryPrimitive r Q)) x) = 0 := by
  have he := BallFluxSign.integral_divergence_eq_zero
    (fun i => (contDiff_realize (pderiv i (boundaryPrimitive r Q))).of_le (by simp))
    (0 : Domain) hr (radialFlux_boundaryPrimitive_zero Q hQ)
  change (∫ x in ball (0 : Domain) r, BallFluxSign.divergence (gradientFlux (boundaryPrimitive r Q)) x) = 0 at he
  simpa only [divergence_gradientFlux] using he

def energy (p : Poly (Fin 4)) (x : Domain) : ℝ := ∑ i : Fin 4, (realize (pderiv i p) x)^2

theorem continuous_energy (p : Poly (Fin 4)) : Continuous (energy p) :=
  continuous_finsetSum _ fun i _ => (contDiff_realize (pderiv i p)).continuous.pow 2

theorem energy_nonneg (p : Poly (Fin 4)) (x : Domain) : 0 ≤ energy p x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (realize (pderiv i p) x)

def energyFlux (p : Poly (Fin 4)) (x : Domain) (i : Fin 4) : ℝ := realize (p*pderiv i p) x

theorem divergence_energyFlux (p : Poly (Fin 4)) (x : Domain) :
    BallFluxSign.divergence (energyFlux p) x = energy p x + realize p x * realize (laplacian p) x := by
  change (∑ i : Fin 4, BallFluxSign.directional (realize (p*pderiv i p)) i x) = _
  simp_rw [directional_realize]
  simp only [pderiv_mul,
    realize, evaluate, map_add, map_mul, Finset.sum_add_distrib, laplacian_apply, map_sum,
    Finset.mul_sum, energy, pow_two]

theorem radialFlux_energy_boundaryPrimitive_zero {r : ℝ} (Q : Poly (Fin 4)) (hQ : coeff 0 Q = 0)
    (x : Domain) (hx : x ∈ sphere (0 : Domain) r) :
    BallFluxSign.radialFlux 0 (energyFlux (boundaryPrimitive r Q)) x = 0 := by
  have he := radialFlux_boundaryPrimitive_zero Q hQ x hx
  calc
    _ = realize (boundaryPrimitive r Q) x *
        BallFluxSign.radialFlux 0 (gradientFlux (boundaryPrimitive r Q)) x := by
      simp only [BallFluxSign.radialFlux, sub_zero, energyFlux, gradientFlux,
        realize, evaluate, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [he,mul_zero]

theorem harmonic_boundaryPrimitive_eq_zero {r : ℝ} (hr : 0 < r) (Q : Poly (Fin 4))
    (hQ : coeff 0 Q = 0) (hΔ : laplacian (boundaryPrimitive r Q) = 0) : boundaryPrimitive r Q = 0 := by
  let p := boundaryPrimitive r Q
  have he := BallFluxSign.integral_divergence_eq_zero
    (fun i => (contDiff_realize (p*pderiv i p)).of_le (by simp)) (0 : Domain) hr
    (radialFlux_energy_boundaryPrimitive_zero Q hQ)
  change (∫ x in ball (0 : Domain) r, BallFluxSign.divergence (energyFlux p) x) = 0 at he
  have hi : (∫ x in ball (0 : Domain) r, energy p x) = 0 := by
    simpa only [divergence_energyFlux, show laplacian p = 0 from hΔ, realize, evaluate,
      map_zero, mul_zero, add_zero] using he
  have hint : IntegrableOn (energy p) (ball (0 : Domain) r) volume :=
    ((continuous_energy p).continuousOn.integrableOn_compact (isCompact_closedBall (0 : Domain) r)).mono_set ball_subset_closedBall
  have hae : energy p =ᵐ[volume.restrict (ball (0 : Domain) r)] (0 : Domain → ℝ) :=
    (integral_eq_zero_iff_of_nonneg (energy_nonneg p) hint).mp hi
  have hpoint : EqOn (energy p) (0 : Domain → ℝ) (ball (0 : Domain) r) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_ball (continuous_energy p).continuousOn continuous_const.continuousOn
  have hder (i : Fin 4) : pderiv i p = 0 := by
    apply PolynomialBallIdentity.eq_zero_of_realize_zero_on_ball hr
    intro x hx
    have hs : (realize (pderiv i p) x)^2 ≤ energy p x :=
      Finset.single_le_sum (fun j _ => sq_nonneg (realize (pderiv j p) x)) (Finset.mem_univ i)
    have hz := hpoint hx
    change energy p x = 0 at hz
    nlinarith [sq_nonneg (realize (pderiv i p) x)]
  have hE : euler p = 0 := by rw [euler_eq_sum]; simp only [hder, mul_zero, Finset.sum_const_zero]
  have hconst : coeff 0 p = 0 := coeff_zero_boundaryPrimitive r Q
  exact euler_injective_of_zero_constant hconst (by simp [coeff]) (by simpa only [map_zero] using hE)

theorem kernel_eq_zero {r : ℝ} (hr : 0 < r) (Q : Poly (Fin 4)) (hQ : coeff 0 Q = 0)
    (hΔ : laplacian (boundaryPrimitive r Q) = 0) : Q = 0 := by
  have hp := harmonic_boundaryPrimitive_eq_zero hr Q hQ hΔ
  have he := euler_boundaryPrimitive r Q hQ
  rw [hp,map_zero] at he
  have hn : radiusSquared - C (r^2) ≠ (0 : Poly (Fin 4)) := by
    intro hz
    have hv := congrArg (MvPolynomial.eval (fun _ : Fin 4 => (0 : ℝ))) hz
    simp only [map_sub, radiusSquared, map_sum, map_pow, eval_X, zero_pow (by norm_num : 2 ≠ 0),
      Finset.sum_const_zero, eval_C, zero_sub, map_zero, neg_eq_zero] at hv
    nlinarith
  exact (mul_eq_zero.mp he.symm).resolve_left hn

theorem constant_laplacian_eq_zero {r : ℝ} (hr : 0 < r) (Q : Poly (Fin 4)) (hQ : coeff 0 Q = 0)
    (c : ℝ) (hΔ : laplacian (boundaryPrimitive r Q) = C c) : c = 0 := by
  have he := integral_laplacian_zero hr Q hQ
  rw [hΔ] at he
  simp only [realize, evaluate, eval_C] at he
  rw [setIntegral_const, smul_eq_mul] at he
  have hm : 0 < volume.real (ball (0 : Domain) r) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
  exact (mul_eq_zero.mp he).resolve_left hm.ne'

theorem kernel_mod_constants_eq_zero {r : ℝ} (hr : 0 < r) (Q : Poly (Fin 4)) (hQ : coeff 0 Q = 0)
    (c : ℝ) (hΔ : laplacian (boundaryPrimitive r Q) = C c) : Q = 0 := by
  have hc := constant_laplacian_eq_zero hr Q hQ c hΔ
  apply kernel_eq_zero hr Q hQ
  simpa only [hc,map_zero] using hΔ

end
end YangMillsUniqueness.Spatial.PolynomialNeumannKernel
