import YangMillsUniqueness.Gauge.WeakCurvatureCovariance
import YangMillsUniqueness.Geometry.CoordinateCovariant
import YangMillsUniqueness.Spatial.WeakNeumannSolver

/-!
# Covariant differentiation through an actual weak orthogonal gauge

A smooth adjoint coefficient pulled back by a W1,2 orthogonal gauge has
an actual L2 covariant weak derivative. Its derivative is the conjugate of
the smooth covariant derivative, with exactly the same L2 norm. Ordinary
H1 regularity is constructed as well. The transformed connection is only
assumed to have the L2 regularity supplied by the weak gauge equation.
This is a local Euclidean step towards the smooth-orbit curvature estimates;
no smoothness or H2 regularity of the gauge is assumed.
-/

namespace YangMillsUniqueness.Gauge.WeakCovariantGauge

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment SmoothConnectionGauge WeakNeumannSolver
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {c : Domain} {r : ℝ}
local notation "μₓ" => domainMeasure (ball c r)

/-- Actual distributional covariant gradient, including the connection term. -/
def HasCovariantGradient (U : Set Domain) (a : Domain → CoefficientFiber rank)
    (f : Domain → MatrixFiber rank) (B : Domain → CoefficientFiber rank) : Prop :=
  WeakGradient U f (fun x => B x - coefficientBracket (a x) (f x))

theorem HasCovariantGradient.congr {U : Set Domain}
    {a b : Domain → CoefficientFiber rank} {f g : Domain → MatrixFiber rank}
    {B C : Domain → CoefficientFiber rank} (h : HasCovariantGradient U a f B)
    (ha : a =ᵐ[domainMeasure U] b) (hf : f =ᵐ[domainMeasure U] g)
    (hB : B =ᵐ[domainMeasure U] C) : HasCovariantGradient U b g C := by
  apply SmoothWeakGradient.weakGradient_congr h hf
  filter_upwards [ha, hf, hB] with x haₓ hfₓ hBₓ
  rw [haₓ, hfₓ, hBₓ]

def valueField (φ : Domain → MatrixFiber rank) (S : Lp (MatrixFiber rank) 2 μₓ)
    (x : Domain) : MatrixFiber rank := MatrixFiber.transpose (S x) * φ x * S x

theorem norm_valueField (φ : Domain → MatrixFiber rank)
    (S : Lp (MatrixFiber rank) 2 μₓ)
    (hS : ∀ᵐ x ∂μₓ, S x * MatrixFiber.transpose (S x) = 1) :
    ∀ᵐ x ∂μₓ, ‖valueField φ S x‖ = ‖φ x‖ := by
  filter_upwards [hS] with x hx
  rw [valueField, norm_right_mul_orthogonal _ _ hx,
    norm_left_mul_orthogonal _ _ (by simpa using hx)]

theorem memLp_valueField_top (φ : Domain → MatrixFiber rank) (hφ : Continuous φ)
    (S : Lp (MatrixFiber rank) 2 μₓ)
    (hS : ∀ᵐ x ∂μₓ, S x * MatrixFiber.transpose (S x) = 1) :
    MemLp (valueField φ S) ∞ μₓ := by
  have hm : AEStronglyMeasurable (valueField φ S) μₓ :=
    ((MatrixFiber.transposeL.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable S)).mul
      hφ.aestronglyMeasurable).mul (Lp.aestronglyMeasurable S)
  exact (SmoothBallMultiplier.memLp_top_ball_of_continuous c r hφ).congr_norm hm
    ((norm_valueField φ S hS).mono fun _ hx => hx.symm)

def value (φ : Domain → MatrixFiber rank) (hφ : Continuous φ)
    (S : Lp (MatrixFiber rank) 2 μₓ)
    (hS : ∀ᵐ x ∂μₓ, S x * MatrixFiber.transpose (S x) = 1) : Lp (MatrixFiber rank) 2 μₓ :=
  ((memLp_valueField_top φ hφ S hS).mono_exponent le_top).toLp (valueField φ S)

theorem value_ae (φ : Domain → MatrixFiber rank) (hφ : Continuous φ)
    (S : Lp (MatrixFiber rank) 2 μₓ)
    (hS : ∀ᵐ x ∂μₓ, S x * MatrixFiber.transpose (S x) = 1) :
    value φ hφ S hS =ᵐ[μₓ] valueField φ S := MemLp.coeFn_toLp _

def covariantCoefficients (A : MatrixConnection rank) (φ : Domain → MatrixFiber rank) :
    MatrixConnection rank := fun x i => CoordinateCovariant.derivative A φ x i

theorem smooth_covariantCoefficients (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (φ : Domain → MatrixFiber rank) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => covariantCoefficients A φ x i) := by
  exact ((hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).add
    (((hA i).mul hφ).sub (hφ.mul (hA i)))

def covariant (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (φ : Domain → MatrixFiber rank) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (S : Lp (MatrixFiber rank) 2 μₓ)
    (hS : ∀ᵐ x ∂μₓ, S x * MatrixFiber.transpose (S x) = 1) : Lp (CoefficientFiber rank) 2 μₓ :=
  conjugated (covariantCoefficients A φ) (smooth_covariantCoefficients A hA φ hφ) S hS

theorem covariant_ae (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (φ : Domain → MatrixFiber rank) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (S : Lp (MatrixFiber rank) 2 μₓ)
    (hS : ∀ᵐ x ∂μₓ, S x * MatrixFiber.transpose (S x) = 1) :
    ∀ᵐ x ∂μₓ, ∀ i, covariant A hA φ hφ S hS x i =
      MatrixFiber.transpose (S x) * CoordinateCovariant.derivative A φ x i * S x :=
  conjugated_ae (covariantCoefficients A φ) (smooth_covariantCoefficients A hA φ hφ) S hS

theorem norm_covariant (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (φ : Domain → MatrixFiber rank) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (S : Lp (MatrixFiber rank) 2 μₓ)
    (hS : ∀ᵐ x ∂μₓ, S x * MatrixFiber.transpose (S x) = 1) :
    ‖covariant A hA φ hφ S hS‖ =
      ‖valueLp c r (covariantCoefficients A φ) (smooth_covariantCoefficients A hA φ hφ)‖ :=
  norm_conjugated _ _ _ _

/-- The weak product rule and differentiated orthogonality prove covariance. -/
theorem hasCovariantGradient (hr : 0 < r)
    (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (φ : Domain → MatrixFiber rank) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (S : Lp (MatrixFiber rank) 2 μₓ) (D : Lp (CoefficientFiber rank) 2 μₓ)
    (hw : WeakGradient (ball c r) S D)
    (hS : ∀ᵐ x ∂μₓ, S x * MatrixFiber.transpose (S x) = 1) :
    HasCovariantGradient (ball c r) (gauged A hA S D hS)
      (value φ hφ.continuous S hS) (covariant A hA φ hφ S hS) := by
  let B : MatrixConnection rank := fun x _ => φ x
  have hB : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i) := fun _ => hφ
  apply SmoothWeakGradient.weakGradient_congr (weakGradient_conjugated hr B hB S D hw hS 0)
  · filter_upwards [conjugated_ae B hB S hS, value_ae φ hφ.continuous S hS] with x hb hv
    exact (hb 0).trans hv.symm
  · filter_upwards [conjugatedGradient_ae B hB S D 0, gauged_ae A hA S D hS,
      value_ae φ hφ.continuous S hS, covariant_ae A hA φ hφ S hS,
      WeakOrthogonalTangent.logarithmicDerivative_skew hr S D hw hS, hS] with x hd ha hv hc ht ho
    ext i
    change conjugatedGradient B hB S D 0 x i =
      covariant A hA φ hφ S hS x i - ⁅gauged A hA S D hS x i, value φ hφ.continuous S hS x⁆
    rw [hd i, ha i, hv, hc i, WeakMaurerCartan.transpose_direction_eq (S x) (D x i) ho (ht i)]
    apply eq_sub_iff_add_eq.mpr
    have halg := CoordinateGauge.Algebra.covariant_derivative (S x) (MatrixFiber.transpose (S x))
      (A x i) (D x i) (φ x) (fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 4) ℝ i)) ho
    rw [add_comm (MatrixFiber.transpose (S x) * A x i * S x)
      (MatrixFiber.transpose (S x) * D x i)] at halg
    simpa only [B, CoordinateCurvature.derivativeArray, CoordinateCovariant.derivative,
      valueField, add_mul] using halg

/-- Ordinary H1 regularity is a conclusion, because the conjugated smooth
coefficient is bounded and the transformed connection is genuinely L2. -/
theorem exists_weakGradient (hr : 0 < r)
    (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (φ : Domain → MatrixFiber rank) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (S : Lp (MatrixFiber rank) 2 μₓ) (D : Lp (CoefficientFiber rank) 2 μₓ)
    (hw : WeakGradient (ball c r) S D)
    (hS : ∀ᵐ x ∂μₓ, S x * MatrixFiber.transpose (S x) = 1) :
    ∃ E : Lp (CoefficientFiber rank) 2 μₓ,
      WeakGradient (ball c r) (value φ hφ.continuous S hS) E ∧
      ∀ᵐ x ∂μₓ, E x + coefficientBracket (gauged A hA S D hS x) (value φ hφ.continuous S hS x) =
        covariant A hA φ hφ S hS x := by
  have hf : MemLp (value φ hφ.continuous S hS) ∞ μₓ :=
    (memLp_valueField_top φ hφ.continuous S hS).ae_eq (value_ae φ hφ.continuous S hS).symm
  have hb := coefficientBracketBilin.memLp_of_bilin 2 (Lp.memLp (gauged A hA S D hS)) hf
  have he : MemLp (fun x => covariant A hA φ hφ S hS x -
      coefficientBracket (gauged A hA S D hS x) (value φ hφ.continuous S hS x)) 2 μₓ :=
    (Lp.memLp (covariant A hA φ hφ S hS)).sub hb
  refine ⟨he.toLp _, ?_, ?_⟩
  · exact SmoothWeakGradient.weakGradient_congr (hasCovariantGradient hr A hA φ hφ S D hw hS)
      (EventuallyEq.refl _ _) he.coeFn_toLp.symm
  · filter_upwards [he.coeFn_toLp] with x hx
    rw [hx]
    exact sub_add_cancel _ _

/-- In particular, every actual transformed curvature coefficient has the
covariant derivative obtained by conjugating the smooth source derivative. -/
theorem curvature_hasCovariantGradient (hr : 0 < r)
    (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (S : Lp (MatrixFiber rank) 2 μₓ) (D : Lp (CoefficientFiber rank) 2 μₓ)
    (hw : WeakGradient (ball c r) S D)
    (hS : ∀ᵐ x ∂μₓ, S x * MatrixFiber.transpose (S x) = 1) (i j : Fin 4) :
    HasCovariantGradient (ball c r) (gauged A hA S D hS)
      (fun x => gaugedCurvature A hA S hS x i j)
      (covariant A hA (fun x => CoordinateCurvature.curvature A x i j)
        (CoordinateCovariant.contDiff_curvature A hA i j) S hS) := by
  apply (hasCovariantGradient hr A hA (fun x => CoordinateCurvature.curvature A x i j)
    (CoordinateCovariant.contDiff_curvature A hA i j) S D hw hS).congr
    (EventuallyEq.refl _ _) ?_ (EventuallyEq.refl _ _)
  filter_upwards [value_ae (fun x => CoordinateCurvature.curvature A x i j)
    (CoordinateCovariant.contDiff_curvature A hA i j).continuous S hS,
    gaugedCurvature_ae A hA S hS] with x hv hF
  exact hv.trans (hF i j).symm

theorem curvature_exists_weakGradient (hr : 0 < r)
    (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (S : Lp (MatrixFiber rank) 2 μₓ) (D : Lp (CoefficientFiber rank) 2 μₓ)
    (hw : WeakGradient (ball c r) S D)
    (hS : ∀ᵐ x ∂μₓ, S x * MatrixFiber.transpose (S x) = 1) (i j : Fin 4) :
    ∃ E : Lp (CoefficientFiber rank) 2 μₓ,
      WeakGradient (ball c r) (fun x => gaugedCurvature A hA S hS x i j) E ∧
      ∀ᵐ x ∂μₓ, E x + coefficientBracket (gauged A hA S D hS x) (gaugedCurvature A hA S hS x i j) =
        covariant A hA (fun x => CoordinateCurvature.curvature A x i j)
          (CoordinateCovariant.contDiff_curvature A hA i j) S hS x := by
  let φ := fun x => CoordinateCurvature.curvature A x i j
  have hφ := CoordinateCovariant.contDiff_curvature A hA i j
  have hval : value φ hφ.continuous S hS =ᵐ[μₓ] fun x => gaugedCurvature A hA S hS x i j := by
    filter_upwards [value_ae φ hφ.continuous S hS, gaugedCurvature_ae A hA S hS] with x hv hF
    exact hv.trans (hF i j).symm
  obtain ⟨E, hE, he⟩ := exists_weakGradient hr A hA φ hφ S D hw hS
  refine ⟨E, SmoothWeakGradient.weakGradient_congr hE hval (EventuallyEq.refl _ _), ?_⟩
  filter_upwards [he, hval] with x hx hv
  rwa [hv] at hx

end
end YangMillsUniqueness.Gauge.WeakCovariantGauge
