import YangMillsUniqueness.Spatial.PolynomialBallDensity
import YangMillsUniqueness.Spatial.PolynomialBallLpDensity
import YangMillsUniqueness.Spatial.HilbertArrayLp

/-!
# Actual matrix polynomial L3 approximation on a four-ball

The genuine finite orthonormal matrix basis transports the scalar
polynomial approximations to the fixed Frobenius fibre. Reconstruction
is exact on L3 classes, including the zero-rank fibre.
-/

namespace YangMillsUniqueness.Spatial.MatrixPolynomialThreeDensity
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment PolynomialNeumannAlgebra PolynomialNeumannCalculus
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable (rank : ℕ) (r : ℝ)

abbrev Index (rank : ℕ) := Fin (Module.finrank ℝ (MatrixFiber rank))
abbrev MatrixL3 (rank : ℕ) (r : ℝ) := Lp (MatrixFiber rank) 3 (domainMeasure (ball (0 : Domain) r))
def basis : OrthonormalBasis (Index rank) ℝ (MatrixFiber rank) := stdOrthonormalBasis ℝ (MatrixFiber rank)

def lift (i : Index rank) : PolynomialBallLpDensity.ScalarL3 r →L[ℝ] MatrixL3 rank r :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (basis rank i)).compLpL 3 (domainMeasure (ball (0 : Domain) r))

def component (i : Index rank) : MatrixL3 rank r →L[ℝ] PolynomialBallLpDensity.ScalarL3 r :=
  (innerSL ℝ (basis rank i)).compLpL 3 (domainMeasure (ball (0 : Domain) r))

theorem lift_ae (i : Index rank) (q : PolynomialBallLpDensity.ScalarL3 r) :
    lift rank r i q =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => q x • basis rank i :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (basis rank i)).coeFn_compLpL q

theorem component_ae (i : Index rank) (q : MatrixL3 rank r) :
    component rank r i q =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => inner ℝ (basis rank i) (q x) :=
  (innerSL ℝ (basis rank i)).coeFn_compLpL q

theorem reconstruct (q : MatrixL3 rank r) : (∑ i : Index rank, lift rank r i (component rank r i q)) = q := by
  have hi (i : Index rank) := (lift_ae rank r i (component rank r i q)).trans
    ((component_ae rank r i q).mono fun x hx => congrArg (fun t : ℝ => t • basis rank i) hx)
  apply Lp.ext
  filter_upwards [HilbertArrayLp.lp_sum_ae (domainMeasure (ball (0 : Domain) r)) 3 Finset.univ
    (fun i => lift rank r i (component rank r i q)), ae_all_iff.mpr hi] with x hs hi
  exact hs.trans ((Finset.sum_congr rfl fun i _ => hi i).trans ((basis rank).sum_repr' (q x)))

def realizeFamily (p : Index rank → Poly (Fin 4)) (x : Domain) : MatrixFiber rank :=
  ∑ i : Index rank, realize (p i) x • basis rank i

def polynomialL3 (p : Index rank → Poly (Fin 4)) : MatrixL3 rank r :=
  ∑ i : Index rank, lift rank r i (PolynomialBallLpDensity.polynomialL3 r (p i))

theorem polynomialL3_ae (p : Index rank → Poly (Fin 4)) :
    polynomialL3 rank r p =ᵐ[domainMeasure (ball (0 : Domain) r)] realizeFamily rank p := by
  have hi (i : Index rank) := (lift_ae rank r i (PolynomialBallLpDensity.polynomialL3 r (p i))).trans
    ((PolynomialBallLpDensity.polynomialL3_ae r (p i)).mono fun x hx => congrArg (fun t : ℝ => t • basis rank i) hx)
  filter_upwards [HilbertArrayLp.lp_sum_ae (domainMeasure (ball (0 : Domain) r)) 3 Finset.univ
    (fun i => lift rank r i (PolynomialBallLpDensity.polynomialL3 r (p i))), ae_all_iff.mpr hi] with x hs hi
  exact hs.trans (Finset.sum_congr rfl fun i _ => hi i)

theorem contDiff_realizeFamily (p : Index rank → Poly (Fin 4)) :
    ContDiff ℝ (⊤ : ℕ∞) (realizeFamily rank p) :=
  ContDiff.sum fun i _ => (contDiff_realize (p i)).smul contDiff_const

theorem tendsto_polynomialL3 (p : ℕ → Index rank → Poly (Fin 4)) (q : MatrixL3 rank r)
    (hp : ∀ i, Tendsto (fun n => PolynomialBallLpDensity.polynomialL3 r (p n i)) atTop (𝓝 (component rank r i q))) :
    Tendsto (fun n => polynomialL3 rank r (p n)) atTop (𝓝 q) := by
  have hs := tendsto_finsetSum Finset.univ (fun i _ =>
    ((lift rank r i).continuous.tendsto (component rank r i q)).comp (hp i))
  rw [reconstruct] at hs
  exact hs

theorem exists_polynomial_sequence (q : MatrixL3 rank r) :
    ∃ p : ℕ → Index rank → Poly (Fin 4), Tendsto (fun n => polynomialL3 rank r (p n)) atTop (𝓝 q) := by
  choose p hp using fun i => PolynomialBallLpDensity.exists_polynomial_sequence r (component rank r i q)
  exact ⟨fun n i => p i n, tendsto_polynomialL3 rank r _ q hp⟩

theorem integral_component (i : Index rank) (q : MatrixL3 rank r) :
    (∫ x, component rank r i q x ∂domainMeasure (ball (0 : Domain) r)) =
      inner ℝ (basis rank i) (∫ x, q x ∂domainMeasure (ball (0 : Domain) r)) := by
  rw [integral_congr_ae (component_ae rank r i q)]
  exact (innerSL ℝ (basis rank i)).integral_comp_comm ((Lp.memLp q).integrable (by norm_num))

theorem exists_mean_zero_polynomial_sequence {r : ℝ} (hr : 0 < r) (q : MatrixL3 rank r)
    (hq : (∫ x, q x ∂domainMeasure (ball (0 : Domain) r)) = 0) :
    ∃ p : ℕ → Index rank → Poly (Fin 4),
      (∀ n i, (∫ x, realize (p n i) x ∂domainMeasure (ball (0 : Domain) r)) = 0) ∧
      Tendsto (fun n => polynomialL3 rank r (p n)) atTop (𝓝 q) := by
  have hi (i : Index rank) :
      (∫ x, component rank r i q x ∂domainMeasure (ball (0 : Domain) r)) = 0 := by
    rw [integral_component, hq, inner_zero_right]
  choose p hmean hp using fun i => PolynomialBallLpDensity.exists_mean_zero_polynomial_sequence hr (component rank r i q) (hi i)
  exact ⟨fun n i => p i n, fun n i => hmean i n, tendsto_polynomialL3 rank r _ q hp⟩


theorem integral_realizeFamily_zero (p : Index rank → Poly (Fin 4))
    (hp : ∀ k, (∫ x in ball (0 : Domain) r, realize (p k) x) = 0) :
    (∫ x in ball (0 : Domain) r, realizeFamily rank p x) = 0 := by
  have hi (k : Index rank) : IntegrableOn (fun x => realize (p k) x • basis rank k) (ball (0 : Domain) r) volume :=
    (((contDiff_realize (p k)).continuous.smul continuous_const).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Domain) r)).mono_set ball_subset_closedBall
  rw [show realizeFamily rank p = (fun x => ∑ k : Index rank, realize (p k) x • basis rank k) from rfl]
  rw [integral_finsetSum Finset.univ (fun k _ => hi k)]
  simp only [integral_smul_const, hp, zero_smul, Finset.sum_const_zero]

theorem polynomialL3_integral_zero (p : Index rank → Poly (Fin 4))
    (hp : ∀ k, (∫ x in ball (0 : Domain) r, realize (p k) x) = 0) :
    (∫ x, polynomialL3 rank r p x ∂domainMeasure (ball (0 : Domain) r)) = 0 := by
  rw [integral_congr_ae (polynomialL3_ae rank r p)]
  exact integral_realizeFamily_zero rank r p hp

/-- The actual matrix L3 forcing approximants satisfy exact Neumann compatibility. -/
theorem exists_compatible_polynomial_sequence {r : ℝ} (hr : 0 < r) (q : MatrixL3 rank r)
    (hq : (∫ x, q x ∂domainMeasure (ball (0 : Domain) r)) = 0) :
    ∃ p : ℕ → Index rank → Poly (Fin 4),
      (∀ n i, (∫ x in ball (0 : Domain) r, realize (p n i) x) = 0) ∧
      (∀ n, (∫ x, polynomialL3 rank r (p n) x ∂domainMeasure (ball (0 : Domain) r)) = 0) ∧
      Tendsto (fun n => polynomialL3 rank r (p n)) atTop (𝓝 q) := by
  obtain ⟨p,hp,hlim⟩ := exists_mean_zero_polynomial_sequence rank hr q hq
  exact ⟨p,hp,fun n => polynomialL3_integral_zero rank r (p n) (hp n),hlim⟩

end
end YangMillsUniqueness.Spatial.MatrixPolynomialThreeDensity
