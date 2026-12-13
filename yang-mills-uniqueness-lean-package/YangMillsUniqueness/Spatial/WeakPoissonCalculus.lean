import YangMillsUniqueness.Spatial.CompactWeakHodge
import YangMillsUniqueness.Spatial.WeakCutoff

/-!
# Weak Poisson identities and constructed second derivatives

Distributional mixed derivatives commute using the actual compact smooth
tests. Consequently a genuine weak gradient has zero distributional curl.
The constructed div--curl regularity theorem then gives actual L2 second
weak derivatives of a compactly supported gradient with L2 divergence.
-/

namespace YangMillsUniqueness.Spatial.WeakPoissonCalculus

noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment WeakDivergence WeakDerivativeConvolution BallPoincare
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem testDerivative_smooth {φ : Domain → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => testDerivative φ x i) :=
  (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

theorem testDerivative_support (φ : Domain → ℝ) (i : Fin 4) :
    tsupport (fun x => testDerivative φ x i) ⊆ tsupport φ := by
  apply closure_minimal ?_ (isClosed_tsupport φ)
  intro x hx
  by_contra hn
  change testDerivative φ x i ≠ 0 at hx
  apply hx
  rw [testDerivative, fderiv_of_notMem_tsupport ℝ hn, zero_apply]

theorem testDerivative_commute {φ : Domain → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (x : Domain) (i j : Fin 4) :
    testDerivative (fun y => testDerivative φ y j) x i =
      testDerivative (fun y => testDerivative φ y i) x j := by
  have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ₂.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x
  unfold testDerivative
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using hφ₂.contDiffAt.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField])
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem weakCurl_gradient {U : Set Domain} {q : Domain → MatrixFiber rank}
    {D : Domain → CoefficientFiber rank} (hw : WeakGradient U q D) :
    WeakExterior.WeakCurl U D (fun _ => (0 : HilbertCurvature.TensorFiber rank)) := by
  intro φ hφ hs hu i j
  have hi := hw (fun x => testDerivative φ x i) (testDerivative_smooth hφ i)
    (hs.fderiv_apply ℝ (EuclideanSpace.single i 1)) ((testDerivative_support φ i).trans hu) j
  have hj := hw (fun x => testDerivative φ x j) (testDerivative_smooth hφ j)
    (hs.fderiv_apply ℝ (EuclideanSpace.single j 1)) ((testDerivative_support φ j).trans hu) i
  have he : (∫ x, testDerivative φ x i • D x j ∂domainMeasure U) =
      ∫ x, testDerivative φ x j • D x i ∂domainMeasure U := by
    apply neg_injective
    rw [← hi.2.2, ← hj.2.2]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change testDerivative (fun y => testDerivative φ y i) x j • q x = _
      rw [testDerivative_commute hφ x j i]
  refine ⟨hi.2.1, hj.2.1, ?_, ?_⟩
  · simp only [PiLp.zero_apply, smul_zero]
    exact integrable_zero _ _ _
  · simp only [PiLp.zero_apply, smul_zero, integral_zero, neg_zero, he, sub_self]

theorem divergence_of_component_gradients {U : Set Domain} (A : Domain → CoefficientFiber rank)
    (D : Fin 4 → Domain → CoefficientFiber rank)
    (hw : ∀ j, WeakGradient U (fun x => A x j) (D j)) :
    HasDivergence U A (fun x => ∑ i : Fin 4, D i x i) := by
  intro φ hφ hs hu
  have hi (i : Fin 4) := hw i φ hφ hs hu i
  refine ⟨fun i => (hi i).1, ?_, ?_⟩
  · simpa only [Finset.smul_sum] using integrable_finsetSum Finset.univ (fun i _ => (hi i).2.1)
  · simp_rw [Finset.smul_sum]
    rw [integral_finsetSum _ (fun i _ => (hi i).2.1)]
    simp only [(hi _).2.2, Finset.sum_neg_distrib]

theorem divergence_add {U : Set Domain} {a b : Domain → CoefficientFiber rank}
    {f g : Domain → MatrixFiber rank} (ha : HasDivergence U a f) (hb : HasDivergence U b g) :
    HasDivergence U (fun x => a x+b x) (fun x => f x+g x) := by
  intro φ hφ hs hu
  obtain ⟨hi, hf, he⟩ := ha φ hφ hs hu
  obtain ⟨hj, hg, hjg⟩ := hb φ hφ hs hu
  refine ⟨fun i => by simpa only [PiLp.add_apply, smul_add, Pi.add_def] using (hi i).add (hj i),
    by simpa only [smul_add, Pi.add_def] using hf.add hg, ?_⟩
  simp only [PiLp.add_apply, smul_add]
  simp_rw [integral_add (hi _) (hj _)]
  rw [Finset.sum_add_distrib, integral_add hf hg, he, hjg, neg_add]

theorem exists_second_derivatives {q : Domain → MatrixFiber rank}
    {D : Domain → CoefficientFiber rank} (hD : MemLp D 2 volume)
    (hw : WeakGradient univ q D) (hs : ∀ i, HasCompactSupport (fun x => D x i))
    (f : Lp (MatrixFiber rank) 2 (volume : Measure Domain)) (hf : HasDivergence univ D f) :
    ∃ H : Fin 4 → Lp (CoefficientFiber rank) 2 (volume : Measure Domain),
      ∀ i, WeakGradient univ (fun x => D x i) (H i) ∧ ‖H i‖ ≤ ‖f‖ := by
  have hc : WeakExterior.WeakCurl univ D (0 : Lp (HilbertCurvature.TensorFiber rank) 2 volume) := by
    apply (weakCurl_gradient hw).congr (EventuallyEq.refl _ _) _
    simp only [domainMeasure, Measure.restrict_univ]
    filter_upwards [Lp.coeFn_zero (HilbertCurvature.TensorFiber rank) 2
      (volume : Measure Domain)] with x hx
    simpa only [Pi.zero_apply] using hx.symm
  simpa only [norm_zero, zero_add] using
    CompactWeakHodge.exists_derivatives (hD.toLp D) hD.coeFn_toLp hs _ f hc hf

end
end YangMillsUniqueness.Spatial.WeakPoissonCalculus
