import YangMillsUniqueness.Geometry.NormalBallGreen
import YangMillsUniqueness.Spatial.WeakBallSmoothDensity

/-!
# Normal Green identity tested by weak Sobolev functions

The smooth normal vector field and its divergence have genuine L2
representatives. The Green identity passes to strong L2 value and gradient
limits through the Hilbert pairing.
-/

namespace YangMillsUniqueness.Geometry.WeakNormalBallGreen

noncomputable section
open MeasureTheory Filter Metric Set WithLp
open CoordinateCurvature Spatial
open Spatial.WeakCoulombAlignment Spatial.BallPoincare
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2

variable {rank : ℕ}

/-- The ordinary coefficient array, with its Euclidean Hilbert norm. -/
def coefficientField (A : MatrixConnection rank) (x : Domain) : CoefficientFiber rank :=
  toLp 2 (A x)

private theorem continuous_coefficientField (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) : Continuous (coefficientField A) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun i => (hA i).continuous))

private theorem continuous_divergence (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) : Continuous (CompactSupportHodge.divergence A) := by
  apply continuous_finsetSum
  intro i _
  exact ((hA i).continuous_fderiv (by simp)).clm_apply continuous_const

private theorem memLp_ball_of_continuous {V : Type*} [NormedAddCommGroup V]
    (c : Domain) (r : ℝ) {f : Domain → V} (hf : Continuous f) :
    MemLp f 2 (domainMeasure (ball c r)) :=
  (memLp_restrict_compact f hf (closedBall c r) (isCompact_closedBall c r) 2).mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)

private theorem integral_inner_of_ae {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ : Measure Domain}
    {v w : Lp V 2 μ} {f g : Domain → V}
    (hv : v =ᵐ[μ] f) (hw : w =ᵐ[μ] g) :
    inner ℝ v w = ∫ x, inner ℝ (f x) (g x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv, hw] with x hx hy
  simp only [hx, hy]

/-- The actual normal Green identity passes through a strongly
convergent sequence of values and weak derivatives. -/
theorem integral_inner_divergence_of_approximation (c : Domain) {r : ℝ} (hr : 0 < r)
    (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i))
    (hν : ∀ x ∈ sphere c r, NormalBallCurrent.normalContraction c A x = 0)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (f : ℕ → Domain → MatrixFiber rank)
    (v : ℕ → Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (G : ℕ → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hf : ∀ n, ContDiff ℝ 1 (f n))
    (hv : ∀ n, v n =ᵐ[domainMeasure (ball c r)] f n)
    (hG : ∀ n, G n =ᵐ[domainMeasure (ball c r)] coordinateGradient (f n))
    (hvlim : Tendsto v atTop (𝓝 q)) (hGlim : Tendsto G atTop (𝓝 D)) :
    (∫ x in ball c r, inner ℝ (q x) (CompactSupportHodge.divergence A x)) =
      -(∫ x in ball c r, inner ℝ (coefficientField A x) (D x)) := by
  let μ := domainMeasure (ball c r)
  have ha : MemLp (coefficientField A) 2 μ :=
    memLp_ball_of_continuous c r (continuous_coefficientField A hA)
  have hb : MemLp (CompactSupportHodge.divergence A) 2 μ :=
    memLp_ball_of_continuous c r (continuous_divergence A hA)
  let a := ha.toLp (coefficientField A)
  let b := hb.toLp (CompactSupportHodge.divergence A)
  have hae : a =ᵐ[μ] coefficientField A := ha.coeFn_toLp
  have hbe : b =ᵐ[μ] CompactSupportHodge.divergence A := hb.coeFn_toLp
  have hpair (n : ℕ) : inner ℝ (v n) b = -inner ℝ a (G n) := by
    rw [integral_inner_of_ae (hv n) hbe, integral_inner_of_ae hae (hG n)]
    apply (NormalBallGreen.integral_inner_divergence c hr A hA hν (f n) (hf n)).trans
    congr 1
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change (∑ i, inner ℝ (BallFluxSign.directional (f n) i x) (A x i)) =
      inner ℝ (coefficientField A x) (coordinateGradient (f n) x)
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    have hi : coordinateGradient (f n) x i = BallFluxSign.directional (f n) i x := rfl
    rw [hi]
    exact real_inner_comm _ _
  have hvl : Tendsto (fun n => inner ℝ (v n) b) atTop (𝓝 (inner ℝ q b)) :=
    hvlim.inner tendsto_const_nhds
  have hgl : Tendsto (fun n => -inner ℝ a (G n)) atTop (𝓝 (-inner ℝ a D)) :=
    (tendsto_const_nhds.inner hGlim).neg
  have hl : inner ℝ q b = -inner ℝ a D :=
    tendsto_nhds_unique hvl (hgl.congr' (Eventually.of_forall fun n => (hpair n).symm))
  rw [integral_inner_of_ae (EventuallyEq.refl (ae μ) _) hbe,
    integral_inner_of_ae hae (EventuallyEq.refl (ae μ) _)] at hl
  exact hl

/-- The normal Green formula for a smooth normal field and every genuine
weak L2 Sobolev test on the whole Euclidean ball. -/
theorem integral_inner_divergence (c : Domain) {r : ℝ} (hr : 0 < r)
    (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i))
    (hν : ∀ x ∈ sphere c r, NormalBallCurrent.normalContraction c A x = 0)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hweak : WeakGradient (ball c r) q D) :
    (∫ x in ball c r, inner ℝ (q x) (CompactSupportHodge.divergence A x)) =
      -(∫ x in ball c r, inner ℝ (coefficientField A x) (D x)) := by
  obtain ⟨f, v, G, hf, hv, hG, hvlim, hGlim⟩ :=
    WeakBallSmoothDensity.exists_smooth_approximation_ball c hr q D hweak
  exact integral_inner_divergence_of_approximation c hr A hA hν q D f v G
    (fun n => (hf n).of_le (by simp)) hv hG hvlim hGlim

/-- Vanishing against actual smooth tests suffices for the complete weak
normal Coulomb predicate for an L2 coefficient field. -/
theorem weakNormalCoulomb_of_smooth_tests (c : Domain) {r : ℝ} (hr : 0 < r)
    (a : Domain → CoefficientFiber rank)
    (ha : MemLp a 2 (domainMeasure (ball c r)))
    (hzero : ∀ f : Domain → MatrixFiber rank, ContDiff ℝ (⊤ : ℕ∞) f →
      (∫ x in ball c r, inner ℝ (a x) (coordinateGradient f x)) = 0) :
    WeakNormalCoulomb (ball c r) a := by
  intro q D htest _hI
  let μ := domainMeasure (ball c r)
  let q₂ := htest.function_memLp.toLp q
  let D₂ := htest.gradient_memLp.toLp D
  let a₂ := ha.toLp a
  have haq : a₂ =ᵐ[μ] a := ha.coeFn_toLp
  have hDq : D₂ =ᵐ[μ] D := htest.gradient_memLp.coeFn_toLp
  have hw : WeakGradient (ball c r) q₂ D₂ :=
    SmoothWeakGradient.weakGradient_congr htest.weak_gradient
      htest.function_memLp.coeFn_toLp.symm hDq.symm
  obtain ⟨f, v, G, hf, _hv, hG, _hqlim, hGlim⟩ :=
    WeakBallSmoothDensity.exists_smooth_approximation_ball c hr q₂ D₂ hw
  have hpair (n : ℕ) : inner ℝ a₂ (G n) = 0 :=
    (integral_inner_of_ae haq (hG n)).trans (hzero (f n) (hf n))
  have ht : Tendsto (fun n => inner ℝ a₂ (G n)) atTop (𝓝 (inner ℝ a₂ D₂)) :=
    tendsto_const_nhds.inner hGlim
  have hz : inner ℝ a₂ D₂ = 0 :=
    tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall
      (fun n => (hpair n).symm)))
  exact (integral_inner_of_ae haq hDq).symm.trans hz

/-- The smooth pointwise normal and divergence conditions realize the
actual weak normal Coulomb test identity on a Euclidean ball. -/
theorem weakNormalCoulomb_of_smooth (c : Domain) {r : ℝ} (hr : 0 < r)
    (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i))
    (hν : ∀ x ∈ sphere c r, NormalBallCurrent.normalContraction c A x = 0)
    (hdiv : ∀ x ∈ ball c r, CompactSupportHodge.divergence A x = 0) :
    WeakNormalCoulomb (ball c r) (coefficientField A) := by
  apply weakNormalCoulomb_of_smooth_tests c hr (coefficientField A)
    (memLp_ball_of_continuous c r (continuous_coefficientField A hA))
  intro f hf
  have h := NormalBallGreen.integral_inner_divergence c hr A hA hν f (hf.of_le (by simp))
  have hz : (∫ x in ball c r, inner ℝ (f x) (CompactSupportHodge.divergence A x)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [self_mem_ae_restrict measurableSet_ball] with x hx
    simp [hdiv x hx]
  have he : (∫ x in ball c r, inner ℝ (coefficientField A x) (coordinateGradient f x)) =
      ∫ x in ball c r, ∑ i, inner ℝ (BallFluxSign.directional f i x) (A x i) := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change inner ℝ (coefficientField A x) (coordinateGradient f x) = _
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact real_inner_comm _ _
  rw [he]
  exact neg_eq_zero.mp (h.symm.trans hz)

end
end YangMillsUniqueness.Geometry.WeakNormalBallGreen
