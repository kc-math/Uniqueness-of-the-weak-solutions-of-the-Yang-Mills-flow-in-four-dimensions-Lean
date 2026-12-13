import YangMillsUniqueness.Geometry.MatrixFiber
import YangMillsUniqueness.Reuse.CurvatureApproximation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Actual matrix-valued coordinate curvature on Euclidean four-space

The derivatives below are Mathlib Frechet derivatives of the connection
coefficients. For C1 connections, all local integral membership is derived
on compact regions, and the actual curvature class is proved equal to the
reused L4/L2 curvature polynomial. No arbitrary derivative-data field or
curvature-identification hypothesis is introduced.

The compact-region membership and continuity proofs adapt the elementary
parts of ApproxYangMills/LocalLpCurvature.lean and CoordinateNonlinearLimits.lean
from the 2026-11-10 approximate-flow project; no regularized-flow modules are
imported. This establishes a smooth coordinate realization, not a complete
Sobolev bundle construction or the weak Yang-Mills uniqueness theorem.
-/

namespace YangMillsUniqueness.Geometry

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff BigOperators

abbrev EuclideanFour := EuclideanSpace ℝ (Fin 4)
abbrev MatrixConnection (rank : ℕ) := EuclideanFour → Fin 4 → MatrixFiber rank

namespace CoordinateCurvature

variable {rank : ℕ}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- Genuine directional Frechet derivatives of the coefficient functions. -/
def derivativeArray (A : MatrixConnection rank) (x : EuclideanFour) :
    Fin 4 → Fin 4 → MatrixFiber rank :=
  fun i j => fderiv ℝ (fun y => A y j) x (EuclideanSpace.basisFun (Fin 4) ℝ i)

/-- The coordinate Yang-Mills curvature, with the actual matrix commutator. -/
def curvature (A : MatrixConnection rank) (x : EuclideanFour) (i j : Fin 4) : MatrixFiber rank :=
  derivativeArray A x i j - derivativeArray A x j i + ⁅A x i, A x j⁆

/-- At differentiable points the derivative input is the derivative of the
actual coefficient restricted to the coordinate line. -/
theorem hasDerivAt_coordinate_line (A : MatrixConnection rank) (x : EuclideanFour)
    (i j : Fin 4) (hA : DifferentiableAt ℝ (fun y => A y j) x) :
    HasDerivAt (fun t : ℝ => A (x + t • EuclideanSpace.basisFun (Fin 4) ℝ i) j)
      (derivativeArray A x i j) 0 := by
  have hp : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.basisFun (Fin 4) ℝ i)
      (EuclideanSpace.basisFun (Fin 4) ℝ i) 0 := by
    simpa only [Pi.add_def, id_eq, zero_add, one_smul] using (hasDerivAt_const (0 : ℝ) x).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.basisFun (Fin 4) ℝ i))
  have hA' : HasFDerivAt (fun y => A y j) (fderiv ℝ (fun y => A y j) x)
      (x + (0 : ℝ) • EuclideanSpace.basisFun (Fin 4) ℝ i) := by
    simpa only [zero_smul, add_zero] using hA.hasFDerivAt
  exact hA'.comp_hasDerivAt 0 hp

theorem curvature_skew (A : MatrixConnection rank) (x : EuclideanFour) (i j : Fin 4) :
    curvature A x j i = -curvature A x i j := by
  simp only [curvature, Ring.lie_def]
  abel

theorem continuous_derivativeArray (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) : Continuous (derivativeArray A) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact ((hA j).continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem continuous_curvature (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) : Continuous (curvature A) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hd (a b : Fin 4) : Continuous (fun x => derivativeArray A x a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp (continuous_derivativeArray A hA))
  exact ((hd i j).sub (hd j i)).add
    (((Reuse.realCommutator (V := MatrixFiber rank)).continuous.comp (hA i).continuous).clm_apply
      (hA j).continuous)

/-- Continuity gives membership on compact regions for every exponent. -/
theorem memLp_restrict_compact {E : Type*} [NormedAddCommGroup E]
    (f : EuclideanFour → E) (hf : Continuous f)
    (K : Set EuclideanFour) (hK : IsCompact K) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict K) := by
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hb : ∀ᵐ x ∂volume.restrict K, ‖f x‖ ≤ C :=
    (ae_restrict_mem hK.isClosed.measurableSet).mono (fun x hx => hC x hx)
  exact (memLp_top_of_bound hf.aestronglyMeasurable C hb).mono_exponent le_top

theorem connection_memLp (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i))
    (K : Set EuclideanFour) (hK : IsCompact K) (p : ℝ≥0∞) :
    MemLp A p (volume.restrict K) :=
  memLp_restrict_compact A (continuous_pi (fun i => (hA i).continuous)) K hK p

theorem derivative_memLp (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i))
    (K : Set EuclideanFour) (hK : IsCompact K) (p : ℝ≥0∞) :
    MemLp (derivativeArray A) p (volume.restrict K) :=
  memLp_restrict_compact _ (continuous_derivativeArray A hA) K hK p

theorem curvature_memLp (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i))
    (K : Set EuclideanFour) (hK : IsCompact K) (p : ℝ≥0∞) :
    MemLp (curvature A) p (volume.restrict K) :=
  memLp_restrict_compact _ (continuous_curvature A hA) K hK p

/-- All data in the Lp curvature polynomial are the actual connection and
its actual spatial derivatives, and all local membership facts are proved. -/
theorem curvature_eq_lp_polynomial (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) (K : Set EuclideanFour) (hK : IsCompact K) :
    CurvatureApproximation.curvature (volume.restrict K)
      ((connection_memLp A hA K hK 4).toLp A)
      ((derivative_memLp A hA K hK 2).toLp (derivativeArray A)) =
      (curvature_memLp A hA K hK 2).toLp (curvature A) := by
  apply Lp.ext
  filter_upwards [CurvatureApproximation.curvature_ae (volume.restrict K)
      ((connection_memLp A hA K hK 4).toLp A)
      ((derivative_memLp A hA K hK 2).toLp (derivativeArray A)),
    (connection_memLp A hA K hK 4).coeFn_toLp,
    (derivative_memLp A hA K hK 2).coeFn_toLp,
    (curvature_memLp A hA K hK 2).coeFn_toLp] with x hf ha hd hc
  rw [hf, ha, hd, hc]
  rfl

/-- Actual coordinate curvature has the initial/approximation trace forced
by the L4 coefficient trace and the L2 trace of actual first derivatives. -/
theorem actual_curvature_trace {α : Type*} {l : Filter α}
    (A : α → MatrixConnection rank) (A₀ : MatrixConnection rank)
    (hA : ∀ n i, ContDiff ℝ 1 (fun x => A n x i))
    (hA₀ : ∀ i, ContDiff ℝ 1 (fun x => A₀ x i))
    (K : Set EuclideanFour) (hK : IsCompact K)
    (hlimA : Tendsto (fun n => (connection_memLp (A n) (hA n) K hK 4).toLp (A n))
      l (𝓝 ((connection_memLp A₀ hA₀ K hK 4).toLp A₀)))
    (hlimD : Tendsto (fun n => (derivative_memLp (A n) (hA n) K hK 2).toLp (derivativeArray (A n)))
      l (𝓝 ((derivative_memLp A₀ hA₀ K hK 2).toLp (derivativeArray A₀)))) :
    Tendsto (fun n => (curvature_memLp (A n) (hA n) K hK 2).toLp (curvature (A n)))
      l (𝓝 ((curvature_memLp A₀ hA₀ K hK 2).toLp (curvature A₀))) := by
  have h := CurvatureApproximation.curvature_trace (volume.restrict K)
    (fun n => (connection_memLp (A n) (hA n) K hK 4).toLp (A n))
    (fun n => (derivative_memLp (A n) (hA n) K hK 2).toLp (derivativeArray (A n)))
    ((connection_memLp A₀ hA₀ K hK 4).toLp A₀)
    ((derivative_memLp A₀ hA₀ K hK 2).toLp (derivativeArray A₀)) hlimA hlimD
  rw [← curvature_eq_lp_polynomial A₀ hA₀ K hK]
  exact h.congr' (Eventually.of_forall (fun n => curvature_eq_lp_polynomial (A n) (hA n) K hK))

/-- Ordinary Euclidean two-form square, including its conventional factor 1/2. -/
def twoFormNormSq (H : Fin 4 → Fin 4 → MatrixFiber rank) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, ‖H i j‖ ^ 2

theorem twoFormNormSq_nonneg (H : Fin 4 → Fin 4 → MatrixFiber rank) :
    0 ≤ twoFormNormSq H := by
  unfold twoFormNormSq
  positivity

/-- The Pi array norm used in the reused integral estimates is controlled by
exactly the ordinary Euclidean two-form norm; no comparison axiom is needed. -/
theorem array_norm_sq_le_twoFormNormSq (H : Fin 4 → Fin 4 → MatrixFiber rank) :
    ‖H‖ ^ 2 ≤ 2 * twoFormNormSq H := by
  let Q : PiLp 2 (fun _ : Fin 4 => PiLp 2 (fun _ : Fin 4 => MatrixFiber rank)) :=
    WithLp.toLp 2 (fun i => WithLp.toLp 2 (H i))
  have hnorm : ‖H‖ ≤ ‖Q‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg Q)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg Q)).mpr
    intro j
    exact (PiLp.norm_apply_le (WithLp.toLp 2 (H i)) j).trans (PiLp.norm_apply_le Q i)
  have hQ : ‖Q‖ ^ 2 = ∑ i, ∑ j, ‖H i j‖ ^ 2 := by
    simp only [Q, PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply]
  have hs := (sq_le_sq₀ (norm_nonneg H) (norm_nonneg Q)).mpr hnorm
  rw [hQ] at hs
  unfold twoFormNormSq
  nlinarith

/-- Conversely the geometric two-form square is at most eight times the
Pi array square in four dimensions. -/
theorem twoFormNormSq_le_array_norm_sq (H : Fin 4 → Fin 4 → MatrixFiber rank) :
    twoFormNormSq H ≤ 8 * ‖H‖ ^ 2 := by
  have hb (i j : Fin 4) : ‖H i j‖ ^ 2 ≤ ‖H‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      ((norm_le_pi_norm (H i) j).trans (norm_le_pi_norm H i))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) =>
    Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => hb i j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  norm_num at hs
  unfold twoFormNormSq
  nlinarith

end CoordinateCurvature

end

end YangMillsUniqueness.Geometry
