import YangMillsUniqueness.Geometry.CoordinateCurvature
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Compact-support Euclidean div--curl energy

All derivatives are the existing actual Frechet coordinate derivatives.
The gradient energy is the full finite Euclidean sum, not the sup norm of
the raw coordinate array. Mixed derivative integrals are identified by
integration by parts and C2 symmetry. This file has no boundary term and
does not prove the normal-boundary estimate on a ball.
-/

namespace YangMillsUniqueness.Geometry.CompactSupportHodge

noncomputable section
open MeasureTheory Set Filter
open CoordinateCurvature
open scoped Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

variable {rank : ℕ}

/-- The ordinary exterior derivative of a matrix-valued one-form. -/
def exteriorDerivative (A : MatrixConnection rank) (x : EuclideanFour)
    (i j : Fin 4) : MatrixFiber rank :=
  derivativeArray A x i j - derivativeArray A x j i

/-- The ordinary Euclidean divergence; the codifferential has opposite sign. -/
def divergence (A : MatrixConnection rank) (x : EuclideanFour) : MatrixFiber rank :=
  ∑ i, derivativeArray A x i i

/-- Full Euclidean squared norm of the first derivative tensor. -/
def gradientNormSq (A : MatrixConnection rank) (x : EuclideanFour) : ℝ :=
  ∑ i, ∑ j, ‖derivativeArray A x i j‖ ^ 2

/-- The derivative tensor with Euclidean L2 norms in both spatial indices. -/
def gradientTensor (A : MatrixConnection rank) (x : EuclideanFour) :
    PiLp 2 (fun _ : Fin 4 => PiLp 2 (fun _ : Fin 4 => MatrixFiber rank)) :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (derivativeArray A x i))

theorem gradientTensor_norm_sq (A : MatrixConnection rank) (x : EuclideanFour) :
    ‖gradientTensor A x‖ ^ 2 = gradientNormSq A x := by
  simp only [gradientTensor, gradientNormSq, PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply]

/-- Coordinate directional derivative of a single matrix field. -/
def coordDeriv (f : EuclideanFour → MatrixFiber rank) (i : Fin 4) (x : EuclideanFour) :
    MatrixFiber rank := fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ i)

theorem contDiff_coordDeriv {f : EuclideanFour → MatrixFiber rank}
    (hf : ContDiff ℝ 2 f) (i : Fin 4) : ContDiff ℝ 1 (coordDeriv f i) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem continuous_coordDeriv {f : EuclideanFour → MatrixFiber rank}
    (hf : ContDiff ℝ 1 f) (i : Fin 4) : Continuous (coordDeriv f i) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasCompactSupport_coordDeriv {f : EuclideanFour → MatrixFiber rank}
    (hf : HasCompactSupport f) (i : Fin 4) : HasCompactSupport (coordDeriv f i) :=
  hf.fderiv_apply ℝ _

/-- C2 regularity suffices for genuine mixed coordinate symmetry. -/
theorem coordDeriv_commute {f : EuclideanFour → MatrixFiber rank}
    (hf : ContDiff ℝ 2 f) (i j : Fin 4) (x : EuclideanFour) :
    coordDeriv (coordDeriv f j) i x = coordDeriv (coordDeriv f i) j x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x
  unfold coordDeriv
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using hf.contDiffAt.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField])
    (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)

private theorem integrable_inner_compact {f g : EuclideanFour → MatrixFiber rank}
    (hf : Continuous f) (hg : Continuous g)
    (hsf : HasCompactSupport f) (hsg : HasCompactSupport g) :
    Integrable (fun x => inner ℝ (f x) (g x)) volume :=
  (hf.inner hg).integrable_of_hasCompactSupport
    (hsf.comp₂_left hsg (inner_zero_left (0 : MatrixFiber rank)))

/-- Actual coordinate integration by parts for compactly supported C1 fields. -/
theorem integral_inner_coordDeriv {f g : EuclideanFour → MatrixFiber rank}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsf : HasCompactSupport f) (hsg : HasCompactSupport g) (i : Fin 4) :
    (∫ x, inner ℝ (f x) (coordDeriv g i x)) =
      -(∫ x, inner ℝ (coordDeriv f i x) (g x)) := by
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ)
    (integrable_inner_compact (continuous_coordDeriv hf i) hg.continuous
      (hasCompactSupport_coordDeriv hsf i) hsg)
    (integrable_inner_compact hf.continuous (continuous_coordDeriv hg i)
      hsf (hasCompactSupport_coordDeriv hsg i))
    (integrable_inner_compact hf.continuous hg.continuous hsf hsg)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)

/-- Crossed first-derivative integrals agree, with C2 mixed symmetry and
all required integrability proved from continuity and compact support. -/
theorem integral_crossed_coordDerivs {f g : EuclideanFour → MatrixFiber rank}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hsf : HasCompactSupport f) (hsg : HasCompactSupport g) (i j : Fin 4) :
    (∫ x, inner ℝ (coordDeriv f i x) (coordDeriv g j x)) =
      ∫ x, inner ℝ (coordDeriv f j x) (coordDeriv g i x) := by
  apply neg_injective
  calc
    -(∫ x, inner ℝ (coordDeriv f i x) (coordDeriv g j x)) =
        ∫ x, inner ℝ (f x) (coordDeriv (coordDeriv g j) i x) :=
      (integral_inner_coordDeriv (hf.of_le (by norm_num)) (contDiff_coordDeriv hg j)
        hsf (hasCompactSupport_coordDeriv hsg j) i).symm
    _ = ∫ x, inner ℝ (f x) (coordDeriv (coordDeriv g i) j x) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only
        rw [coordDeriv_commute hg i j x]
    _ = -(∫ x, inner ℝ (coordDeriv f j x) (coordDeriv g i x)) :=
      integral_inner_coordDeriv (hf.of_le (by norm_num)) (contDiff_coordDeriv hg i)
        hsf (hasCompactSupport_coordDeriv hsg i) j

/-- Pure finite-array algebra, valid without symmetry of the input array. -/
theorem twoFormNormSq_antisymmetrize (H : Fin 4 → Fin 4 → MatrixFiber rank) :
    twoFormNormSq (fun i j => H i j - H j i) =
      (∑ i, ∑ j, ‖H i j‖ ^ 2) - ∑ i, ∑ j, inner ℝ (H i j) (H j i) := by
  unfold twoFormNormSq
  simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  have hs : (∑ i, ∑ j, ‖H j i‖ ^ 2) = ∑ i, ∑ j, ‖H i j‖ ^ 2 :=
    Finset.sum_comm
  rw [hs]
  ring

/-- Pointwise gradient/curl algebra with the crossed derivative term
retained. The boundary analogue can use this same actual expression. -/
theorem gradientNormSq_eq_curl_add_cross (A : MatrixConnection rank) (x : EuclideanFour) :
    gradientNormSq A x = twoFormNormSq (exteriorDerivative A x) +
      ∑ i, ∑ j, inner ℝ (derivativeArray A x i j) (derivativeArray A x j i) := by
  change gradientNormSq A x =
    twoFormNormSq (fun i j => derivativeArray A x i j - derivativeArray A x j i) + _
  rw [twoFormNormSq_antisymmetrize]
  unfold gradientNormSq
  ring

theorem divergence_norm_sq (A : MatrixConnection rank) (x : EuclideanFour) :
    ‖divergence A x‖ ^ 2 =
      ∑ i, ∑ j, inner ℝ (derivativeArray A x i i) (derivativeArray A x j j) := by
  rw [divergence, ← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum]
  exact Finset.sum_comm

/-- All products of first coordinate derivatives are genuinely integrable. -/
theorem derivative_inner_integrable (A : MatrixConnection rank)
    (hA : ∀ j, ContDiff ℝ 1 (fun x => A x j))
    (hs : ∀ j, HasCompactSupport (fun x => A x j)) (i j k l : Fin 4) :
    Integrable (fun x => inner ℝ (derivativeArray A x i j) (derivativeArray A x k l))
      volume :=
  integrable_inner_compact (continuous_coordDeriv (hA j) i)
    (continuous_coordDeriv (hA l) k) (hasCompactSupport_coordDeriv (hs j) i)
    (hasCompactSupport_coordDeriv (hs l) k)

/-- The mixed tensor contraction equals the divergence contraction after
integration. Both sides are actual first-derivative expressions. -/
theorem integral_crossed_derivativeArray (A : MatrixConnection rank)
    (hA : ∀ j, ContDiff ℝ 2 (fun x => A x j))
    (hs : ∀ j, HasCompactSupport (fun x => A x j)) (i j : Fin 4) :
    (∫ x, inner ℝ (derivativeArray A x i j) (derivativeArray A x j i)) =
      ∫ x, inner ℝ (derivativeArray A x i i) (derivativeArray A x j j) := by
  have h := integral_crossed_coordDerivs (hA j) (hA i) (hs j) (hs i) i j
  apply h.trans
  apply integral_congr_ae
  exact Eventually.of_forall fun x => real_inner_comm _ _

/-- The compact-support Euclidean Hodge identity, with the conventional
two-form factor one half and the full Euclidean gradient energy. -/
theorem integral_hodge_energy (A : MatrixConnection rank)
    (hA : ∀ j, ContDiff ℝ 2 (fun x => A x j))
    (hs : ∀ j, HasCompactSupport (fun x => A x j)) :
    (∫ x, gradientNormSq A x) =
      (∫ x, twoFormNormSq (exteriorDerivative A x)) +
        ∫ x, ‖divergence A x‖ ^ 2 := by
  have hA₁ (j : Fin 4) : ContDiff ℝ 1 (fun x => A x j) := (hA j).of_le (by norm_num)
  have hi := derivative_inner_integrable A hA₁ hs
  have hcross : Integrable
      (fun x => ∑ i, ∑ j, inner ℝ (derivativeArray A x i j) (derivativeArray A x j i))
      volume := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j j i
  have hgrad : Integrable (gradientNormSq A) volume := by
    unfold gradientNormSq
    apply integrable_finsetSum _
    intro i _
    apply integrable_finsetSum _
    intro j _
    simpa only [real_inner_self_eq_norm_sq] using hi i j i j
  have hcurl : Integrable (fun x => twoFormNormSq (exteriorDerivative A x)) volume := by
    apply (hgrad.sub hcross).congr
    exact Eventually.of_forall fun x => by
      dsimp only [Pi.sub_apply]
      rw [gradientNormSq_eq_curl_add_cross]
      exact add_sub_cancel_right _ _
  have hsum : (∫ x, ∑ i, ∑ j,
      inner ℝ (derivativeArray A x i j) (derivativeArray A x j i)) =
      ∫ x, ‖divergence A x‖ ^ 2 := by
    simp_rw [divergence_norm_sq]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j j i),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i i j j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hi i j j i),
      integral_finsetSum _ (fun j _ => hi i i j j)]
    apply Finset.sum_congr rfl
    intro j _
    exact integral_crossed_derivativeArray A hA hs i j
  calc
    (∫ x, gradientNormSq A x) =
        ∫ x, twoFormNormSq (exteriorDerivative A x) +
          ∑ i, ∑ j, inner ℝ (derivativeArray A x i j) (derivativeArray A x j i) := by
      apply integral_congr_ae
      exact Eventually.of_forall (gradientNormSq_eq_curl_add_cross A)
    _ = (∫ x, twoFormNormSq (exteriorDerivative A x)) +
        ∫ x, ‖divergence A x‖ ^ 2 := by rw [integral_add hcurl hcross, hsum]

end
end YangMillsUniqueness.Geometry.CompactSupportHodge
