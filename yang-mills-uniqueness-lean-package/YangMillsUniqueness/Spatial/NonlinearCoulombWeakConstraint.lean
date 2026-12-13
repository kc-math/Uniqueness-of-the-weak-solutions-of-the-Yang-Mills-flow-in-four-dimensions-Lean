import YangMillsUniqueness.Spatial.NonlinearCoulombGeometric
import YangMillsUniqueness.Spatial.NonlinearCoulombDerivative
import YangMillsUniqueness.Spatial.SobolevMeanDecomposition

/-!
# The analytic Coulomb expression is the genuine weak gauge divergence

The full normal Coulomb coefficient identity and the actual weighted
Green formula give every H1 test for the same gauge flux. Zero normal
trace of the actual exponential is an explicit boundary hypothesis here.
It implies exact integral compatibility and the literal compact-smooth
weak-divergence predicate, without coefficient derivatives or a solver.
-/

namespace YangMillsUniqueness.Spatial.NonlinearCoulombWeakConstraint
noncomputable section
open MeasureTheory Geometry Set Metric Filter WithLp
open WeakCoulombAlignment ThirdSobolevGraph NonlinearCoulombData NonlinearCoulombMap
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (hr : 0 < r)

def gaugeFlux (a : Coefficient rank 0 r) (u : NonlinearCoulombGeometric.Strong rank r) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)) :=
  NonlinearCoulombConnection.flux 0 hr a
      (ThirdSobolevAlgebra.exponential 0 hr (-u)) (ThirdSobolevAlgebra.exponential 0 hr u) +
    NonlinearCoulombGeometric.leftFlux hr
      (ThirdSobolevAlgebra.exponential 0 hr (-u)) (ThirdSobolevAlgebra.exponential 0 hr u)

theorem gaugeFlux_ae (a : Coefficient rank 0 r) (u : NonlinearCoulombGeometric.Strong rank r) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i,
      gaugeFlux hr a u x i =
        value (ball (0 : Domain) r) (ThirdSobolevAlgebra.exponential 0 hr (-u)) x*a x i*
          value (ball (0 : Domain) r) (ThirdSobolevAlgebra.exponential 0 hr u) x +
        value (ball (0 : Domain) r) (ThirdSobolevAlgebra.exponential 0 hr (-u)) x*
          gradient (ball (0 : Domain) r) (ThirdSobolevAlgebra.exponential 0 hr u) x i := by
  filter_upwards [Lp.coeFn_add
      (NonlinearCoulombConnection.flux 0 hr a (ThirdSobolevAlgebra.exponential 0 hr (-u)) (ThirdSobolevAlgebra.exponential 0 hr u))
      (NonlinearCoulombGeometric.leftFlux hr (ThirdSobolevAlgebra.exponential 0 hr (-u)) (ThirdSobolevAlgebra.exponential 0 hr u)),
    NonlinearCoulombConnection.flux_ae 0 hr a (ThirdSobolevAlgebra.exponential 0 hr (-u)) (ThirdSobolevAlgebra.exponential 0 hr u),
    NonlinearCoulombGeometric.leftFlux_ae hr (ThirdSobolevAlgebra.exponential 0 hr (-u)) (ThirdSobolevAlgebra.exponential 0 hr u)]
    with x hs hc hg
  intro i
  exact congrArg (fun v : CoefficientFiber rank => v i) hs |>.trans (congrArg₂ (· + ·) (hc i) (hg i))

theorem constraint_split (a : Coefficient rank 0 r) (u : NonlinearCoulombGeometric.Strong rank r) :
    constraint 0 hr a u =
      NonlinearCoulombConnection.coefficientExpansion 0 hr a
        (ThirdSobolevAlgebra.exponential 0 hr (-u)) (ThirdSobolevAlgebra.exponential 0 hr u) +
      NonlinearCoulombGeometric.leftSource hr
        (ThirdSobolevAlgebra.exponential 0 hr (-u)) (ThirdSobolevAlgebra.exponential 0 hr u) := by
  exact (sub_add_cancel _ _).symm

theorem full_weak_of_normal (a : Coefficient rank 0 r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (u : NonlinearCoulombGeometric.Strong rank r)
    (hS : ThirdNeumannOperator.normal hr (ThirdSobolevAlgebra.exponential 0 hr u) = 0)
    (w : NonlinearCoulombGeometric.Test rank r) :
    inner ℝ (gaugeFlux hr a u) (SobolevTraceLinear.graphGradient w) =
      -inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (constraint 0 hr a u))
        (SobolevTraceLinear.graphValue w) := by
  have hc := NonlinearCoulombConnection.pairing 0 hr a ha
    (ThirdSobolevAlgebra.exponential 0 hr (-u)) (ThirdSobolevAlgebra.exponential 0 hr u) w
  have hg := NonlinearCoulombGeometric.left_pairing_zero hr
    (ThirdSobolevAlgebra.exponential 0 hr (-u)) (ThirdSobolevAlgebra.exponential 0 hr u) hS w
  rw [gaugeFlux,inner_add_left,hc,hg,constraint_split,map_add,inner_add_left]
  ring

theorem constraint_mean_of_normal (a : Coefficient rank 0 r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (u : NonlinearCoulombGeometric.Strong rank r)
    (hS : ThirdNeumannOperator.normal hr (ThirdSobolevAlgebra.exponential 0 hr u) = 0) :
    (∫ x, constraint 0 hr a u x ∂domainMeasure (ball (0 : Domain) r)) = 0 := by
  let f := FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (constraint 0 hr a u)
  have hz (v : MatrixFiber rank) :
      inner ℝ (NeumannBoundaryData.integralL (domainMeasure (ball (0 : Domain) r)) f) v = 0 := by
    have h := full_weak_of_normal hr a ha u hS (SobolevMeanDecomposition.constant v)
    rw [SobolevMeanDecomposition.graphGradient_constant,inner_zero_right,
      SobolevMeanDecomposition.graphValue_constant,NeumannBoundaryData.inner_const] at h
    linarith
  have hf := inner_self_eq_zero.mp (hz (NeumannBoundaryData.integralL (domainMeasure (ball (0 : Domain) r)) f))
  rw [NeumannBoundaryData.integralL_apply] at hf
  exact (integral_congr_ae (FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r))
    (constraint 0 hr a u))).symm.trans hf

theorem hasDivergence_of_pairing
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)))
    (f : Lp (MatrixFiber rank) 2 (domainMeasure (ball (0 : Domain) r)))
    (hz : ∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
      inner ℝ D (SobolevTraceLinear.graphGradient w) = -inner ℝ f (SobolevTraceLinear.graphValue w)) :
    WeakDivergence.HasDivergence (ball (0 : Domain) r) D f := by
  intro φ hφ hs _hφU
  have hφ₂ : MemLp φ 2 (domainMeasure (ball (0 : Domain) r)) :=
    (hφ.continuous.memLp_of_hasCompactSupport (μ := volume) hs).restrict _
  have hdφ₂ (i : Fin 4) : MemLp (fun x => testDerivative φ x i) 2 (domainMeasure (ball (0 : Domain) r)) :=
    ((WeakPoissonCalculus.testDerivative_smooth hφ i).continuous.memLp_of_hasCompactSupport
      (μ := volume) (hs.fderiv_apply ℝ (EuclideanSpace.single i 1))).restrict _
  have hi (i : Fin 4) : Integrable (fun x => testDerivative φ x i • D x i) (domainMeasure (ball (0 : Domain) r)) := by
    apply (WeakSobolevClosed.scalarTest_integrable (ball (0 : Domain) r) _ (hdφ₂ i)
      (WeakSobolevClosed.coefficientProjection (ball (0 : Domain) r) i D)).congr
    filter_upwards [WeakSobolevClosed.coefficientProjection_ae (ball (0 : Domain) r) i D] with x hx
    rw [hx]
  have hf : Integrable (fun x => φ x • f x) (domainMeasure (ball (0 : Domain) r)) :=
    WeakSobolevClosed.scalarTest_integrable (ball (0 : Domain) r) _ hφ₂ f
  refine ⟨hi,hf,?_⟩
  apply ext_inner_left ℝ
  intro v
  let η : Domain → MatrixFiber rank := fun x => φ x • v
  have hη : ContDiff ℝ (⊤ : ℕ∞) η := hφ.smul contDiff_const
  have hsη : HasCompactSupport η := hs.smul_right
  have hmη : MemLp η 2 (domainMeasure (ball (0 : Domain) r)) :=
    (hη.continuous.memLp_of_hasCompactSupport (μ := volume) hsη).restrict _
  have hmG : MemLp (BallPoincare.coordinateGradient η) 2 (domainMeasure (ball (0 : Domain) r)) :=
    ((BallPoincare.continuous_coordinateGradient (hη.of_le (by simp))).memLp_of_hasCompactSupport
      (μ := volume) (CompactWeakHodge.coordinateGradient_compact hsη)).restrict _
  let V := hmη.toLp η
  let G := hmG.toLp (BallPoincare.coordinateGradient η)
  have hw : WeakGradient (ball (0 : Domain) r) V G := SmoothWeakGradient.weakGradient_congr
    (SmoothWeakGradient.weakGradient_coordinateGradient (hη.of_le (by simp)) _)
      hmη.coeFn_toLp.symm hmG.coeFn_toLp.symm
  let w : SobolevTraceLinear.Space rank (0 : Domain) r :=
    ⟨toLp 2 (V,G),(WeakSobolevClosed.mem_weakGraph_iff (ball (0 : Domain) r) _).mpr hw⟩
  have he : inner ℝ D G = -inner ℝ f V := hz w
  have hdη (x : Domain) (i : Fin 4) : BallPoincare.coordinateGradient η x i = testDerivative φ x i • v := by
    rw [SmoothWeakGradient.coordinateGradient_apply]
    change fderiv ℝ (fun y => φ y • v) x (EuclideanSpace.single i 1) = _
    rw [fderiv_smul_const (hφ.differentiable (by simp) x) v]
    rfl
  have hl : inner ℝ D G = inner ℝ v
      (∑ i : Fin 4, ∫ x, testDerivative φ x i • D x i ∂domainMeasure (ball (0 : Domain) r)) := by
    rw [L2.inner_def]
    calc
      _ = ∫ x, inner ℝ v (∑ i : Fin 4, testDerivative φ x i • D x i) ∂domainMeasure (ball (0 : Domain) r) := by
        apply integral_congr_ae
        filter_upwards [hmG.coeFn_toLp] with x hx
        change inner ℝ (D x) (G x) = _
        rw [hx]
        simp only [PiLp.inner_apply,hdη,inner_sum,real_inner_smul_right]
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_comm]
      _ = _ := by
        rw [integral_inner (integrable_finsetSum Finset.univ (fun i _ => hi i)) v,
          integral_finsetSum Finset.univ (fun i _ => hi i)]
  have hfr : inner ℝ f V = inner ℝ v (∫ x, φ x • f x ∂domainMeasure (ball (0 : Domain) r)) := by
    rw [L2.inner_def]
    calc
      _ = ∫ x, inner ℝ v (φ x • f x) ∂domainMeasure (ball (0 : Domain) r) := by
        apply integral_congr_ae
        filter_upwards [hmη.coeFn_toLp] with x hx
        change inner ℝ (f x) (V x) = _
        rw [hx]
        change inner ℝ (f x) (φ x • v) = _
        simp only [real_inner_smul_right]
        rw [real_inner_comm]
      _ = _ := integral_inner hf v
  rw [inner_neg_right]
  exact hl.symm.trans (he.trans (congrArg Neg.neg hfr))

theorem hasDivergence_of_normal (a : Coefficient rank 0 r) (ha : WeakNormalCoulomb (ball (0 : Domain) r) a)
    (u : NonlinearCoulombGeometric.Strong rank r)
    (hS : ThirdNeumannOperator.normal hr (ThirdSobolevAlgebra.exponential 0 hr u) = 0) :
    WeakDivergence.HasDivergence (ball (0 : Domain) r) (gaugeFlux hr a u) (constraint 0 hr a u) := by
  exact WeakDivergence.congr_ae
    (hasDivergence_of_pairing (gaugeFlux hr a u)
      (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (constraint 0 hr a u))
      (full_weak_of_normal hr a ha u hS))
    (EventuallyEq.refl _ _) (FiniteMeasureThree.lower_ae _ _)

end
end YangMillsUniqueness.Spatial.NonlinearCoulombWeakConstraint
