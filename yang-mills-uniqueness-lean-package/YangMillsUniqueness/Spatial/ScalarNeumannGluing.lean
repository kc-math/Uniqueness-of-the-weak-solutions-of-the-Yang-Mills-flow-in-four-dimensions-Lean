import YangMillsUniqueness.Geometry.BallFluxSign
import YangMillsUniqueness.Spatial.NewtonFundamentalSolutionDistribution

/-!
# Genuine scalar Neumann Green identities and weak gluing on a ball

Two actual smooth scalar gradients with zero radial normal derivative
have a piecewise gradient whose weak divergence is the piecewise
classical Laplacian. Interior and exterior Green identities are proved
from the actual divergence theorem, rather than assuming a seam identity.
This module does not construct the Kelvin extension or an elliptic bound.
-/

namespace YangMillsUniqueness.Spatial.ScalarNeumannGluing
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment NewtonFundamentalSolutionDistribution
open scoped ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable

def pairing (u φ : Domain → ℝ) (x : Domain) : ℝ :=
  ∑ i : Fin 4, derivative φ i x * derivative u i x

def NormalZero (r : ℝ) (u : Domain → ℝ) : Prop :=
  ∀ x ∈ sphere (0 : Domain) r, (∑ i : Fin 4, x i * derivative u i x) = 0

theorem coordinate_derivative_sum (u : Domain → ℝ) (x : Domain) :
    (∑ i : Fin 4, x i*derivative u i x) = fderiv ℝ u x x := by
  have hs : (∑ i : Fin 4, x i • EuclideanSpace.single i 1) = x := by
    simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x
  have h := congrArg (fderiv ℝ u x) hs
  simpa only [map_sum,map_smul,smul_eq_mul,derivative,testDerivative] using h

theorem normalZero_of_radial (u : Domain → ℝ) {r : ℝ}
    (hν : ∀ x, ‖x‖=r → fderiv ℝ u x x=0) : NormalZero r u := by
  intro x hx
  rw [coordinate_derivative_sum]
  exact hν x (by simpa only [mem_sphere,dist_zero_right] using hx)

theorem pairing_integrable {u φ : Domain → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : HasCompactSupport φ) : Integrable (pairing u φ) (volume : Measure Domain) := by
  apply integrable_finsetSum Finset.univ
  intro i _
  exact ((smooth_derivative hφ i).continuous.mul (smooth_derivative hu i).continuous).integrable_of_hasCompactSupport
    (compact_derivative hs i).mul_right

theorem source_integrable {u φ : Domain → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : HasCompactSupport φ) : Integrable (fun x => φ x * laplacian u x) (volume : Measure Domain) :=
  (hφ.continuous.mul (smooth_laplacian hu).continuous).integrable_of_hasCompactSupport hs.mul_right

theorem integral_pairing {u φ : Domain → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : HasCompactSupport φ) :
    (∫ x : Domain, pairing u φ x) = -(∫ x : Domain, φ x * laplacian u x) := by
  have hi (i : Fin 4) : Integrable (fun x => derivative φ i x*derivative u i x) volume :=
    ((smooth_derivative hφ i).continuous.mul (smooth_derivative hu i).continuous).integrable_of_hasCompactSupport
      (compact_derivative hs i).mul_right
  have hj (i : Fin 4) : Integrable (fun x => φ x*derivative (derivative u i) i x) volume :=
    (hφ.continuous.mul (smooth_derivative (smooth_derivative hu i) i).continuous).integrable_of_hasCompactSupport hs.mul_right
  have he (i : Fin 4) : (∫ x : Domain, derivative φ i x*derivative u i x) =
      -(∫ x : Domain, φ x*derivative (derivative u i) i x) := by
    simpa only [mul_comm] using integral_parts (smooth_derivative hu i) hφ hs i
  simp only [pairing,laplacian,Finset.mul_sum]
  rw [integral_finsetSum Finset.univ (fun i _ => hi i),
    integral_finsetSum Finset.univ (fun i _ => hj i)]
  simp only [he,Finset.sum_neg_distrib]

theorem integral_pairing_ball {r : ℝ} (hr : 0 < r) {u φ : Domain → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hν : NormalZero r u) :
    (∫ x in ball (0 : Domain) r, pairing u φ x) =
      -(∫ x in ball (0 : Domain) r, φ x*laplacian u x) := by
  let A : Domain → Fin 4 → ℝ := fun x i => φ x*derivative u i x
  have hA (i : Fin 4) : ContDiff ℝ 1 (fun x => A x i) :=
    (hφ.mul (smooth_derivative hu i)).of_le (by simp)
  have hflux (x : Domain) (hx : x ∈ sphere (0 : Domain) r) :
      BallFluxSign.radialFlux 0 A x = 0 := by
    change (∑ i : Fin 4, (x-0) i*(φ x*derivative u i x)) = 0
    simp only [sub_zero]
    calc
      _ = φ x*(∑ i : Fin 4, x i*derivative u i x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hν x hx,mul_zero]
  have hz := BallFluxSign.integral_divergence_eq_zero hA (0 : Domain) hr hflux
  have hd (x : Domain) : BallFluxSign.divergence A x =
      pairing u φ x+φ x*laplacian u x := by
    have hterm (i : Fin 4) : BallFluxSign.directional (fun y => A y i) i x =
        derivative φ i x*derivative u i x+φ x*derivative (derivative u i) i x := by
      have hp := ((hφ.differentiable (by simp) x).hasFDerivAt).mul
        (((smooth_derivative hu i).differentiable (by simp) x).hasFDerivAt)
      change fderiv ℝ (φ * derivative u i) x (BallFluxSign.e i) = _
      rw [hp.fderiv]
      simp only [add_apply,smul_apply,smul_eq_mul]
      have hei : BallFluxSign.e i = EuclideanSpace.single i 1 := by
        ext j
        simp [BallFluxSign.e,PiLp.single_apply]
      rw [hei]
      change φ x*derivative (derivative u i) i x+derivative u i x*derivative φ i x = _
      ring
    simp only [BallFluxSign.divergence,hterm,pairing,laplacian,Finset.sum_add_distrib,Finset.mul_sum]
  have hc1 : Continuous (pairing u φ) := by
    exact continuous_finsetSum _ (fun i _ => (smooth_derivative hφ i).continuous.mul (smooth_derivative hu i).continuous)
  have hc2 : Continuous (fun x => φ x*laplacian u x) := hφ.continuous.mul (smooth_laplacian hu).continuous
  have hlocal {f : Domain → ℝ} (hf : Continuous f) : IntegrableOn f (ball (0 : Domain) r) volume :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Domain) r)).mono_set ball_subset_closedBall
  simp_rw [hd] at hz
  rw [integral_add (hlocal hc1) (hlocal hc2)] at hz
  linarith

def gluedPairing (r : ℝ) (u v φ : Domain → ℝ) : Domain → ℝ :=
  (ball (0 : Domain) r).piecewise (pairing u φ) (pairing v φ)

def gluedSource (r : ℝ) (u v : Domain → ℝ) : Domain → ℝ :=
  (ball (0 : Domain) r).piecewise (laplacian u) (laplacian v)

theorem integral_glued {r : ℝ} (hr : 0 < r) {u v φ : Domain → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ)
    (hνu : NormalZero r u) (hνv : NormalZero r v) :
    (∫ x : Domain, gluedPairing r u v φ x) = -(∫ x : Domain, φ x*gluedSource r u v x) := by
  have hiu := pairing_integrable hu hφ hs
  have hiv := pairing_integrable hv hφ hs
  have hfu := source_integrable hu hφ hs
  have hfv := source_integrable hv hφ hs
  have hg := integral_pairing hv hφ hs
  have hgu := integral_pairing_ball hr hu hφ hνu
  have hgv := integral_pairing_ball hr hv hφ hνv
  have hsplitg := integral_add_compl (s := ball (0 : Domain) r) measurableSet_ball hiv
  have hsplitf := integral_add_compl (s := ball (0 : Domain) r) measurableSet_ball hfv
  have he : (fun x => φ x*gluedSource r u v x) =
      (ball (0 : Domain) r).piecewise (fun x => φ x*laplacian u x) (fun x => φ x*laplacian v x) := by
    funext x
    by_cases hx : x ∈ ball (0 : Domain) r
    · rw [gluedSource,piecewise_eq_of_mem _ _ _ hx,piecewise_eq_of_mem _ _ _ hx]
    · rw [gluedSource,piecewise_eq_of_notMem _ _ _ hx,piecewise_eq_of_notMem _ _ _ hx]
  rw [gluedPairing,integral_piecewise measurableSet_ball hiu.integrableOn hiv.integrableOn,
    he,integral_piecewise measurableSet_ball hfu.integrableOn hfv.integrableOn]
  linarith

end
end YangMillsUniqueness.Spatial.ScalarNeumannGluing
