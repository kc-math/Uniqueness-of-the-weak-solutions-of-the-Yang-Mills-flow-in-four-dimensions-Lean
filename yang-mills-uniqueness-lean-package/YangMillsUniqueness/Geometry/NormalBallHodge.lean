import YangMillsUniqueness.Geometry.CompactSupportHodge
import YangMillsUniqueness.Geometry.NormalBallCurrent
import YangMillsUniqueness.Geometry.BallFluxSign
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Euclidean normal-boundary div--curl energy

The interior current identity uses actual derivatives and C2 mixed
symmetry. The normal boundary condition implies a nonnegative radial
current, and the proved ball divergence sign gives the smooth Euclidean
Gaffney bound. No boundary-flux identity or integral estimate is assumed.
Weak boundary regularity and curved metrics remain separate tasks.
-/

namespace YangMillsUniqueness.Geometry.NormalBallHodge

noncomputable section
open MeasureTheory Set Metric Filter
open CoordinateCurvature CompactSupportHodge
open scoped ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

variable {rank : ℕ}

/-- Product differentiation of one actual scalar current summand. -/
theorem directional_current_summand (A : MatrixConnection rank)
    (hA : ∀ j, ContDiff ℝ 2 (fun x => A x j)) (x : EuclideanFour) (i j k : Fin 4) :
    fderiv ℝ (fun y => inner ℝ (A y i) (derivativeArray A y j j) -
      inner ℝ (A y j) (derivativeArray A y j i)) x
        (EuclideanSpace.basisFun (Fin 4) ℝ k) =
      (inner ℝ (A x i) (coordDeriv (coordDeriv (fun y => A y j) j) k x) +
        inner ℝ (derivativeArray A x k i) (derivativeArray A x j j)) -
      (inner ℝ (A x j) (coordDeriv (coordDeriv (fun y => A y i) j) k x) +
        inner ℝ (derivativeArray A x k j) (derivativeArray A x j i)) := by
  have ha (l : Fin 4) : DifferentiableAt ℝ (fun y => A y l) x :=
    (hA l).differentiable (by norm_num) x
  have hd (l m : Fin 4) : DifferentiableAt ℝ (fun y => derivativeArray A y l m) x :=
    (contDiff_coordDeriv (hA m) l).differentiable (by simp) x
  rw [fderiv_fun_sub ((ha i).inner ℝ (hd j j)) ((ha j).inner ℝ (hd j i)),
    sub_apply, fderiv_inner_apply ℝ (ha i) (hd j j),
    fderiv_inner_apply ℝ (ha j) (hd j i)]
  rfl

/-- The second derivative terms in the summed current cancel by genuine
C2 symmetry and swapping the finite coordinate indices. -/
theorem mixed_current_sum_eq (A : MatrixConnection rank)
    (hA : ∀ j, ContDiff ℝ 2 (fun x => A x j)) (x : EuclideanFour) :
    (∑ i, ∑ j, inner ℝ (A x i)
      (coordDeriv (coordDeriv (fun y => A y j) j) i x)) =
      ∑ i, ∑ j, inner ℝ (A x j)
        (coordDeriv (coordDeriv (fun y => A y i) j) i x) := by
  calc
    _ = ∑ i, ∑ j, inner ℝ (A x i)
        (coordDeriv (coordDeriv (fun y => A y j) i) j x) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [coordDeriv_commute (hA j) i j x]
    _ = _ := Finset.sum_comm

/-- The actual divergence of the current formula is the difference of
the divergence contraction and the crossed derivative contraction. -/
theorem divergence_current_formula (A : MatrixConnection rank)
    (hA : ∀ j, ContDiff ℝ 2 (fun x => A x j)) (x : EuclideanFour) :
    (∑ i, fderiv ℝ (fun y => ∑ j,
      (inner ℝ (A y i) (derivativeArray A y j j) -
        inner ℝ (A y j) (derivativeArray A y j i))) x
          (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
      ‖divergence A x‖ ^ 2 -
        ∑ i, ∑ j, inner ℝ (derivativeArray A x i j) (derivativeArray A x j i) := by
  have ha (l : Fin 4) : DifferentiableAt ℝ (fun y => A y l) x :=
    (hA l).differentiable (by norm_num) x
  have hd (l m : Fin 4) : DifferentiableAt ℝ (fun y => derivativeArray A y l m) x :=
    (contDiff_coordDeriv (hA m) l).differentiable (by simp) x
  have he (i : Fin 4) :
      fderiv ℝ (fun y => ∑ j,
        (inner ℝ (A y i) (derivativeArray A y j j) -
          inner ℝ (A y j) (derivativeArray A y j i))) x
            (EuclideanSpace.basisFun (Fin 4) ℝ i) =
        ∑ j, ((inner ℝ (A x i) (coordDeriv (coordDeriv (fun y => A y j) j) i x) +
          inner ℝ (derivativeArray A x i i) (derivativeArray A x j j)) -
        (inner ℝ (A x j) (coordDeriv (coordDeriv (fun y => A y i) j) i x) +
          inner ℝ (derivativeArray A x i j) (derivativeArray A x j i))) := by
    rw [fderiv_fun_sum (u := Finset.univ)
      (A := fun j y => inner ℝ (A y i) (derivativeArray A y j j) -
        inner ℝ (A y j) (derivativeArray A y j i)) (fun j _ =>
      ((ha i).inner ℝ (hd j j)).sub ((ha j).inner ℝ (hd j i))),
      sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact directional_current_summand A hA x i j i
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [mixed_current_sum_eq A hA x, divergence_norm_sq]
  ring

/-- C2 one-form coefficients give a C1 scalar current. -/
theorem contDiff_current_formula (A : MatrixConnection rank)
    (hA : ∀ j, ContDiff ℝ 2 (fun x => A x j)) (i : Fin 4) :
    ContDiff ℝ 1 (fun x => ∑ j,
      (inner ℝ (A x i) (derivativeArray A x j j) -
        inner ℝ (A x j) (derivativeArray A x j i))) := by
  apply ContDiff.sum
  intro j _
  exact (((hA i).of_le (by norm_num)).inner ℝ (contDiff_coordDeriv (hA j) j)).sub
    (((hA j).of_le (by norm_num)).inner ℝ (contDiff_coordDeriv (hA i) j))

theorem continuous_gradientNormSq (A : MatrixConnection rank)
    (hA : ∀ j, ContDiff ℝ 1 (fun x => A x j)) : Continuous (gradientNormSq A) := by
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact (continuous_coordDeriv (hA j) i).norm.pow 2

theorem continuous_curlNormSq (A : MatrixConnection rank)
    (hA : ∀ j, ContDiff ℝ 1 (fun x => A x j)) :
    Continuous (fun x => twoFormNormSq (exteriorDerivative A x)) := by
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact ((continuous_coordDeriv (hA j) i).sub (continuous_coordDeriv (hA i) j)).norm.pow 2

theorem continuous_divergenceNormSq (A : MatrixConnection rank)
    (hA : ∀ j, ContDiff ℝ 1 (fun x => A x j)) :
    Continuous (fun x => ‖divergence A x‖ ^ 2) := by
  apply Continuous.pow
  apply Continuous.norm
  apply continuous_finsetSum
  intro i _
  exact continuous_coordDeriv (hA i) i

/-- The current used in the boundary proof is exactly the one whose
actual scalar divergence gives the Hodge energy difference. -/
theorem divergence_current (A : MatrixConnection rank)
    (hA : ∀ j, ContDiff ℝ 2 (fun x => A x j)) (x : EuclideanFour) :
    BallFluxSign.divergence (NormalBallCurrent.current A) x =
      twoFormNormSq (exteriorDerivative A x) + ‖divergence A x‖ ^ 2 -
        gradientNormSq A x := by
  calc
    _ = ‖divergence A x‖ ^ 2 -
        ∑ i, ∑ j, inner ℝ (derivativeArray A x i j) (derivativeArray A x j i) :=
      divergence_current_formula A hA x
    _ = _ := by rw [gradientNormSq_eq_curl_add_cross]; ring

/-- The smooth Euclidean normal-boundary Gaffney estimate on a four-ball.
The constant in front of the two energy terms is exactly one. Actual
normal vanishing is the sole boundary premise; no flux premise is supplied. -/
theorem integral_gradientNormSq_le (x₀ : EuclideanFour) {r : ℝ} (hr : 0 < r)
    (A : MatrixConnection rank) (hA : ∀ j, ContDiff ℝ 2 (fun x => A x j))
    (hnormal : ∀ x ∈ sphere x₀ r, NormalBallCurrent.normalContraction x₀ A x = 0) :
    (∫ x in ball x₀ r, gradientNormSq A x) ≤
      (∫ x in ball x₀ r, twoFormNormSq (exteriorDerivative A x)) +
        ∫ x in ball x₀ r, ‖divergence A x‖ ^ 2 := by
  have hA₁ (j : Fin 4) : ContDiff ℝ 1 (fun x => A x j) := (hA j).of_le (by norm_num)
  have hF (i : Fin 4) : ContDiff ℝ 1 (fun x => NormalBallCurrent.current A x i) :=
    contDiff_current_formula A hA i
  have hflux (x : EuclideanFour) (hx : x ∈ sphere x₀ r) :
      0 ≤ BallFluxSign.radialFlux x₀ (NormalBallCurrent.current A) x :=
    NormalBallCurrent.normal_current_nonneg x₀ hr A hA₁ hnormal hx
  have hnonneg := BallFluxSign.integral_divergence_nonneg hF x₀ hr hflux
  have hgrad : IntegrableOn (gradientNormSq A) (ball x₀ r) :=
    ((continuous_gradientNormSq A hA₁).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ r)).mono_set ball_subset_closedBall
  have hcurl : IntegrableOn (fun x => twoFormNormSq (exteriorDerivative A x)) (ball x₀ r) :=
    ((continuous_curlNormSq A hA₁).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ r)).mono_set ball_subset_closedBall
  have hdiv : IntegrableOn (fun x => ‖divergence A x‖ ^ 2) (ball x₀ r) :=
    ((continuous_divergenceNormSq A hA₁).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ r)).mono_set ball_subset_closedBall
  have heq : (∫ x in ball x₀ r, BallFluxSign.divergence (NormalBallCurrent.current A) x) =
      (∫ x in ball x₀ r, twoFormNormSq (exteriorDerivative A x)) +
        (∫ x in ball x₀ r, ‖divergence A x‖ ^ 2) -
          ∫ x in ball x₀ r, gradientNormSq A x := by
    simp_rw [divergence_current A hA]
    have hsum : IntegrableOn (fun x =>
        twoFormNormSq (exteriorDerivative A x) + ‖divergence A x‖ ^ 2) (ball x₀ r) :=
      hcurl.add hdiv
    rw [integral_sub hsum hgrad, integral_add hcurl hdiv]
  rw [heq] at hnonneg
  linarith

/-- For a smooth normal Coulomb one-form, its full Euclidean derivative
energy is controlled by its ordinary exterior derivative energy. -/
theorem integral_gradientNormSq_le_curl_of_coulomb
    (x₀ : EuclideanFour) {r : ℝ} (hr : 0 < r)
    (A : MatrixConnection rank) (hA : ∀ j, ContDiff ℝ 2 (fun x => A x j))
    (hnormal : ∀ x ∈ sphere x₀ r, NormalBallCurrent.normalContraction x₀ A x = 0)
    (hdiv : ∀ x ∈ ball x₀ r, divergence A x = 0) :
    (∫ x in ball x₀ r, gradientNormSq A x) ≤
      ∫ x in ball x₀ r, twoFormNormSq (exteriorDerivative A x) := by
  have hz : (∫ x in ball x₀ r, ‖divergence A x‖ ^ 2) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [self_mem_ae_restrict measurableSet_ball] with x hx
    simp [hdiv x hx]
  simpa only [hz, add_zero] using integral_gradientNormSq_le x₀ hr A hA hnormal

end
end YangMillsUniqueness.Geometry.NormalBallHodge
