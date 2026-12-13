import YangMillsUniqueness.Spatial.PolynomialBallDensity
import YangMillsUniqueness.Spatial.MeanZeroPolynomialBallDensity
import YangMillsUniqueness.Spatial.HilbertArrayLp

/-!
# Actual matrix polynomial L2 approximation on a four-ball

The genuine finite orthonormal matrix basis transports the scalar
polynomial approximations to the fixed Frobenius fibre. Reconstruction
is exact on L2 classes, including the zero-rank fibre.
-/

namespace YangMillsUniqueness.Spatial.MatrixPolynomialBallDensity
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment PolynomialNeumannAlgebra PolynomialNeumannCalculus
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable (rank : ℕ) (r : ℝ)

abbrev Index (rank : ℕ) := Fin (Module.finrank ℝ (MatrixFiber rank))
abbrev MatrixL2 (rank : ℕ) (r : ℝ) := Lp (MatrixFiber rank) 2 (domainMeasure (ball (0 : Domain) r))
def basis : OrthonormalBasis (Index rank) ℝ (MatrixFiber rank) := stdOrthonormalBasis ℝ (MatrixFiber rank)

def lift (i : Index rank) : PolynomialBallDensity.ScalarL2 r →L[ℝ] MatrixL2 rank r :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (basis rank i)).compLpL 2 (domainMeasure (ball (0 : Domain) r))

def component (i : Index rank) : MatrixL2 rank r →L[ℝ] PolynomialBallDensity.ScalarL2 r :=
  (innerSL ℝ (basis rank i)).compLpL 2 (domainMeasure (ball (0 : Domain) r))

theorem lift_ae (i : Index rank) (q : PolynomialBallDensity.ScalarL2 r) :
    lift rank r i q =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => q x • basis rank i :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (basis rank i)).coeFn_compLpL q

theorem component_ae (i : Index rank) (q : MatrixL2 rank r) :
    component rank r i q =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => inner ℝ (basis rank i) (q x) :=
  (innerSL ℝ (basis rank i)).coeFn_compLpL q

theorem reconstruct (q : MatrixL2 rank r) : (∑ i : Index rank, lift rank r i (component rank r i q)) = q := by
  have hi (i : Index rank) := (lift_ae rank r i (component rank r i q)).trans
    ((component_ae rank r i q).mono fun x hx => congrArg (fun t : ℝ => t • basis rank i) hx)
  apply Lp.ext
  filter_upwards [HilbertArrayLp.lp_sum_ae (domainMeasure (ball (0 : Domain) r)) 2 Finset.univ
    (fun i => lift rank r i (component rank r i q)), ae_all_iff.mpr hi] with x hs hi
  exact hs.trans ((Finset.sum_congr rfl fun i _ => hi i).trans ((basis rank).sum_repr' (q x)))

def realizeFamily (p : Index rank → Poly (Fin 4)) (x : Domain) : MatrixFiber rank :=
  ∑ i : Index rank, realize (p i) x • basis rank i

def polynomialL2 (p : Index rank → Poly (Fin 4)) : MatrixL2 rank r :=
  ∑ i : Index rank, lift rank r i (PolynomialBallDensity.polynomialL2 r (p i))

theorem polynomialL2_ae (p : Index rank → Poly (Fin 4)) :
    polynomialL2 rank r p =ᵐ[domainMeasure (ball (0 : Domain) r)] realizeFamily rank p := by
  have hi (i : Index rank) := (lift_ae rank r i (PolynomialBallDensity.polynomialL2 r (p i))).trans
    ((PolynomialBallDensity.polynomialL2_ae r (p i)).mono fun x hx => congrArg (fun t : ℝ => t • basis rank i) hx)
  filter_upwards [HilbertArrayLp.lp_sum_ae (domainMeasure (ball (0 : Domain) r)) 2 Finset.univ
    (fun i => lift rank r i (PolynomialBallDensity.polynomialL2 r (p i))), ae_all_iff.mpr hi] with x hs hi
  exact hs.trans (Finset.sum_congr rfl fun i _ => hi i)

theorem contDiff_realizeFamily (p : Index rank → Poly (Fin 4)) :
    ContDiff ℝ (⊤ : ℕ∞) (realizeFamily rank p) :=
  ContDiff.sum fun i _ => (contDiff_realize (p i)).smul contDiff_const

theorem tendsto_polynomialL2 (p : ℕ → Index rank → Poly (Fin 4)) (q : MatrixL2 rank r)
    (hp : ∀ i, Tendsto (fun n => PolynomialBallDensity.polynomialL2 r (p n i)) atTop (𝓝 (component rank r i q))) :
    Tendsto (fun n => polynomialL2 rank r (p n)) atTop (𝓝 q) := by
  have hs := tendsto_finsetSum Finset.univ (fun i _ =>
    ((lift rank r i).continuous.tendsto (component rank r i q)).comp (hp i))
  rw [reconstruct] at hs
  exact hs

theorem exists_polynomial_sequence (q : MatrixL2 rank r) :
    ∃ p : ℕ → Index rank → Poly (Fin 4), Tendsto (fun n => polynomialL2 rank r (p n)) atTop (𝓝 q) := by
  choose p hp using fun i => MeanZeroPolynomialBallDensity.exists_polynomial_sequence r (component rank r i q)
  exact ⟨fun n i => p i n, tendsto_polynomialL2 rank r _ q hp⟩

theorem integral_component (i : Index rank) (q : MatrixL2 rank r) :
    (∫ x, component rank r i q x ∂domainMeasure (ball (0 : Domain) r)) =
      inner ℝ (basis rank i) (∫ x, q x ∂domainMeasure (ball (0 : Domain) r)) := by
  rw [integral_congr_ae (component_ae rank r i q)]
  exact (innerSL ℝ (basis rank i)).integral_comp_comm ((Lp.memLp q).integrable (by norm_num))

theorem exists_mean_zero_polynomial_sequence {r : ℝ} (hr : 0 < r) (q : MatrixL2 rank r)
    (hq : (∫ x, q x ∂domainMeasure (ball (0 : Domain) r)) = 0) :
    ∃ p : ℕ → Index rank → Poly (Fin 4),
      (∀ n i, (∫ x, realize (p n i) x ∂domainMeasure (ball (0 : Domain) r)) = 0) ∧
      Tendsto (fun n => polynomialL2 rank r (p n)) atTop (𝓝 q) := by
  have hi (i : Index rank) :
      (∫ x, component rank r i q x ∂domainMeasure (ball (0 : Domain) r)) = 0 := by
    rw [integral_component, hq, inner_zero_right]
  choose p hmean hp using fun i => MeanZeroPolynomialBallDensity.exists_mean_zero_polynomial_sequence hr (component rank r i q) (hi i)
  exact ⟨fun n i => p i n, fun n i => hmean i n, tendsto_polynomialL2 rank r _ q hp⟩

end
end YangMillsUniqueness.Spatial.MatrixPolynomialBallDensity
