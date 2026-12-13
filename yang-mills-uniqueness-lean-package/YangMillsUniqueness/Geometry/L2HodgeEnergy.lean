import YangMillsUniqueness.Spatial.SobolevConvolutionDerivatives

/-!
# The actual Hodge energy identity without compact support

All products required by integration by parts are proved integrable by
L2 Holder. Genuine smooth fields with L2 values, first derivatives and
second derivatives therefore satisfy the full-space Hodge identity.
This removes compact support from the smoothing regularity argument.
-/

namespace YangMillsUniqueness.Geometry.L2HodgeEnergy

noncomputable section
open MeasureTheory Spatial Set Filter
open WeakCoulombAlignment CompactSupportHodge CoordinateCurvature SobolevConvolutionDerivatives
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {rank : ℕ}

theorem inner_integrable {f g : EuclideanFour → MatrixFiber rank}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) : Integrable (fun x => inner ℝ (f x) (g x)) volume :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hf hg)

theorem integral_inner_coordDeriv {f g : EuclideanFour → MatrixFiber rank}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hfm : MemLp f 2 volume) (hgm : MemLp g 2 volume)
    (i : Fin 4) (hdf : MemLp (coordDeriv f i) 2 volume) (hdg : MemLp (coordDeriv g i) 2 volume) :
    (∫ x, inner ℝ (f x) (coordDeriv g i x)) = -(∫ x, inner ℝ (coordDeriv f i x) (g x)) :=
  integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := innerSL ℝ)
    (inner_integrable hdf hgm) (inner_integrable hfm hdg) (inner_integrable hfm hgm)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)

theorem integral_crossed_coordDerivs {f g : EuclideanFour → MatrixFiber rank}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hfm : TwoJetLp f) (hgm : TwoJetLp g) (i j : Fin 4) :
    (∫ x, inner ℝ (coordDeriv f i x) (coordDeriv g j x)) =
      ∫ x, inner ℝ (coordDeriv f j x) (coordDeriv g i x) := by
  apply neg_injective
  calc
    -(∫ x, inner ℝ (coordDeriv f i x) (coordDeriv g j x)) =
        ∫ x, inner ℝ (f x) (coordDeriv (coordDeriv g j) i x) :=
      (integral_inner_coordDeriv (hf.of_le (by norm_num)) (contDiff_coordDeriv hg j)
        hfm.1 (hgm.2.1 j) i (hfm.2.1 i) (hgm.2.2 i j)).symm
    _ = ∫ x, inner ℝ (f x) (coordDeriv (coordDeriv g i) j x) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change inner ℝ (f x) (coordDeriv (coordDeriv g j) i x) = _
        rw [coordDeriv_commute hg i j x]
    _ = -(∫ x, inner ℝ (coordDeriv f j x) (coordDeriv g i x)) :=
      integral_inner_coordDeriv (hf.of_le (by norm_num)) (contDiff_coordDeriv hg i)
        hfm.1 (hgm.2.1 i) j (hfm.2.1 j) (hgm.2.2 j i)

theorem derivative_inner_integrable (A : MatrixConnection rank)
    (hA : ∀ j, TwoJetLp (fun x => A x j)) (i j k l : Fin 4) :
    Integrable (fun x => inner ℝ (derivativeArray A x i j) (derivativeArray A x k l)) volume :=
  inner_integrable ((hA j).2.1 i) ((hA l).2.1 k)

theorem integral_crossed_derivativeArray (A : MatrixConnection rank)
    (hA : ∀ j, ContDiff ℝ 2 (fun x => A x j))
    (hjet : ∀ j, TwoJetLp (fun x => A x j)) (i j : Fin 4) :
    (∫ x, inner ℝ (derivativeArray A x i j) (derivativeArray A x j i)) =
      ∫ x, inner ℝ (derivativeArray A x i i) (derivativeArray A x j j) := by
  apply (integral_crossed_coordDerivs (hA j) (hA i) (hjet j) (hjet i) i j).trans
  apply integral_congr_ae
  exact Eventually.of_forall fun x => real_inner_comm _ _

theorem gradient_integrable (A : MatrixConnection rank) (hjet : ∀ j, TwoJetLp (fun x => A x j)) :
    Integrable (gradientNormSq A) volume := by
  apply integrable_finsetSum _
  intro i _
  apply integrable_finsetSum _
  intro j _
  simpa only [real_inner_self_eq_norm_sq] using derivative_inner_integrable A hjet i j i j

theorem integral_hodge_energy (A : MatrixConnection rank)
    (hA : ∀ j, ContDiff ℝ 2 (fun x => A x j)) (hjet : ∀ j, TwoJetLp (fun x => A x j)) :
    (∫ x, gradientNormSq A x) = (∫ x, twoFormNormSq (exteriorDerivative A x)) + ∫ x, ‖divergence A x‖^2 := by
  have hi := derivative_inner_integrable A hjet
  have hcross : Integrable
      (fun x => ∑ i : Fin 4, ∑ j : Fin 4, inner ℝ (derivativeArray A x i j) (derivativeArray A x j i)) volume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j j i
  have hgrad := gradient_integrable A hjet
  have hcurl : Integrable (fun x => twoFormNormSq (exteriorDerivative A x)) volume := by
    apply (hgrad.sub hcross).congr
    exact Eventually.of_forall fun x => by
      change gradientNormSq A x - (∑ i, ∑ j, inner ℝ (derivativeArray A x i j) (derivativeArray A x j i)) = _
      rw [gradientNormSq_eq_curl_add_cross]
      exact add_sub_cancel_right _ _
  have hsum : (∫ x, ∑ i, ∑ j, inner ℝ (derivativeArray A x i j) (derivativeArray A x j i)) =
      ∫ x, ‖divergence A x‖^2 := by
    simp_rw [divergence_norm_sq]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j j i),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i i j j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hi i j j i), integral_finsetSum _ (fun j _ => hi i i j j)]
    exact Finset.sum_congr rfl fun j _ => integral_crossed_derivativeArray A hA hjet i j
  calc
    (∫ x, gradientNormSq A x) = ∫ x, twoFormNormSq (exteriorDerivative A x) +
        ∑ i, ∑ j, inner ℝ (derivativeArray A x i j) (derivativeArray A x j i) := by
      apply integral_congr_ae
      exact Eventually.of_forall (gradientNormSq_eq_curl_add_cross A)
    _ = _ := by rw [integral_add hcurl hcross, hsum]

end
end YangMillsUniqueness.Geometry.L2HodgeEnergy
