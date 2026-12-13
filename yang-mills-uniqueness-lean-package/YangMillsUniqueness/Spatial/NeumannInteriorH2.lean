import YangMillsUniqueness.Spatial.InteriorPoissonH2
import YangMillsUniqueness.Spatial.NeumannBoundaryData

/-!
# Interior H2 of the same constructed base Neumann solution

Matrix-valued compact smooth tests turn the actual variational equation
into the literal distributional equation Delta u = -f. The already
constructed zero-coefficient Neumann inverse with homogeneous flux
therefore has actual L2 second weak derivatives on every inner ball.
Boundary H2 and the W2,p inverse remain separate outstanding steps.
-/

namespace YangMillsUniqueness.Spatial.NeumannInteriorH2

noncomputable section
open MeasureTheory Geometry Set Filter Metric
open WeakCoulombAlignment WeakDivergence WeakSobolevClosed WeakSobolevNeumann
open SobolevTraceLinear NeumannBoundaryData BallPoincare
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {c : Domain} {R : ℝ}

theorem hasDivergence_of_variational (z : MeanZeroSpace (rank := rank) (ball c R))
    (f : Lp (MatrixFiber rank) 2 (domainMeasure (ball c R)))
    (hz : ∀ w : Space rank c R, inner ℝ (gradient (ball c R) z) (graphGradient w) =
      inner ℝ f (graphValue w)) :
    HasDivergence (ball c R) (gradient (ball c R) z) (fun x => -f x) := by
  intro φ hφ hs _hφU
  let D := gradient (ball c R) z
  have hφ₂ : MemLp φ 2 (domainMeasure (ball c R)) :=
    (hφ.continuous.memLp_of_hasCompactSupport (μ := volume) hs).restrict _
  have hdφ₂ (i : Fin 4) : MemLp (fun x => testDerivative φ x i) 2 (domainMeasure (ball c R)) :=
    ((WeakPoissonCalculus.testDerivative_smooth hφ i).continuous.memLp_of_hasCompactSupport
      (μ := volume) (hs.fderiv_apply ℝ (EuclideanSpace.single i 1))).restrict _
  have hi (i : Fin 4) : Integrable (fun x => testDerivative φ x i • D x i) (domainMeasure (ball c R)) := by
    apply (WeakSobolevClosed.scalarTest_integrable (ball c R) _ (hdφ₂ i)
      (coefficientProjection (ball c R) i D)).congr
    filter_upwards [coefficientProjection_ae (ball c R) i D] with x hx
    rw [hx]
  have hf : Integrable (fun x => φ x • f x) (domainMeasure (ball c R)) :=
    WeakSobolevClosed.scalarTest_integrable (ball c R) _ hφ₂ f
  have hvec : (∑ i : Fin 4, ∫ x, testDerivative φ x i • D x i ∂domainMeasure (ball c R)) =
      ∫ x, φ x • f x ∂domainMeasure (ball c R) := by
    apply ext_inner_left ℝ
    intro v
    let η : Domain → MatrixFiber rank := fun x => φ x • v
    have hη : ContDiff ℝ (⊤ : ℕ∞) η := hφ.smul contDiff_const
    have hsη : HasCompactSupport η := hs.smul_right
    have hmη : MemLp η 2 (domainMeasure (ball c R)) :=
      (hη.continuous.memLp_of_hasCompactSupport (μ := volume) hsη).restrict _
    have hmG : MemLp (coordinateGradient η) 2 (domainMeasure (ball c R)) :=
      ((continuous_coordinateGradient (hη.of_le (by simp))).memLp_of_hasCompactSupport
        (μ := volume) (CompactWeakHodge.coordinateGradient_compact hsη)).restrict _
    let V := hmη.toLp η
    let G := hmG.toLp (coordinateGradient η)
    have hw : WeakGradient (ball c R) V G := SmoothWeakGradient.weakGradient_congr
      (SmoothWeakGradient.weakGradient_coordinateGradient (hη.of_le (by simp)) _)
        hmη.coeFn_toLp.symm hmG.coeFn_toLp.symm
    let w : Space rank c R := ⟨WithLp.toLp 2 (V,G), (mem_weakGraph_iff (ball c R) _).mpr hw⟩
    have he : inner ℝ D G = inner ℝ f V := hz w
    have hdη (x : Domain) (i : Fin 4) : coordinateGradient η x i = testDerivative φ x i • v := by
      rw [SmoothWeakGradient.coordinateGradient_apply]
      change fderiv ℝ (fun y => φ y • v) x (EuclideanSpace.single i 1) = _
      rw [fderiv_smul_const (hφ.differentiable (by simp) x) v]
      rfl
    have hl : inner ℝ D G = inner ℝ v
        (∑ i : Fin 4, ∫ x, testDerivative φ x i • D x i ∂domainMeasure (ball c R)) := by
      rw [L2.inner_def]
      calc
        _ = ∫ x, inner ℝ v (∑ i : Fin 4, testDerivative φ x i • D x i) ∂domainMeasure (ball c R) := by
          apply integral_congr_ae
          filter_upwards [hmG.coeFn_toLp] with x hx
          change inner ℝ (D x) (G x) = _
          rw [hx]
          simp only [PiLp.inner_apply, hdη, inner_sum, real_inner_smul_right]
          apply Finset.sum_congr rfl
          intro i _
          rw [real_inner_comm]
        _ = _ := by
          rw [integral_inner (integrable_finsetSum Finset.univ (fun i _ => hi i)) v,
            integral_finsetSum Finset.univ (fun i _ => hi i)]
    have hr : inner ℝ f V = inner ℝ v (∫ x, φ x • f x ∂domainMeasure (ball c R)) := by
      rw [L2.inner_def]
      calc
        _ = ∫ x, inner ℝ v (φ x • f x) ∂domainMeasure (ball c R) := by
          apply integral_congr_ae
          filter_upwards [hmη.coeFn_toLp] with x hx
          change inner ℝ (f x) (V x) = _
          rw [hx]
          change inner ℝ (f x) (φ x • v) = _
          simp only [real_inner_smul_right]
          rw [real_inner_comm]
        _ = _ := integral_inner hf v
    exact hl.symm.trans (he.trans hr)
  refine ⟨hi, ?_, ?_⟩
  · simpa only [smul_neg, Pi.neg_def] using hf.neg
  · simpa only [smul_neg, integral_neg, neg_neg] using hvec

def baseSolution (hR : 0 < R) (f : Lp (MatrixFiber rank) 2 (domainMeasure (ball c R))) :
    MeanZeroSpace (rank := rank) (ball c R) := ballInverse hR 0 (by simp) (f,0)

theorem baseSolution_divergence (hR : 0 < R) (f : Lp (MatrixFiber rank) 2 (domainMeasure (ball c R)))
    (hf : (∫ x, f x ∂domainMeasure (ball c R)) = 0) :
    HasDivergence (ball c R) (gradient (ball c R) (baseSolution hR f)) (fun x => -f x) := by
  apply hasDivergence_of_variational _ f
  intro w
  have hd : compatibility (c := c) (r := R) (f,0) = 0 := by
    simp only [compatibility, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply,
      map_zero, smul_zero, add_zero, integralL_apply, hf]
  have he := ballInverse_full_spec hR 0 (by simp) (f,0) hd w
  simpa only [baseSolution, flux, map_zero, zero_apply, add_zero, load_apply,
    inner_zero_left, mul_zero] using he

theorem baseSolution_interior_hessian (hR : 0 < R)
    (f : Lp (MatrixFiber rank) 2 (domainMeasure (ball c R)))
    (hf : (∫ x, f x ∂domainMeasure (ball c R)) = 0) {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ H : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)),
      ∀ i, WeakGradient (ball c r) (fun x => gradient (ball c R) (baseSolution hR f) x i) (H i) := by
  let z := baseSolution hR f
  have hw := ((mem_meanZeroGraph_iff (ball c R) z.val).mp z.property).1
  obtain ⟨H, hH⟩ := InteriorPoissonH2.exists_second_derivatives c hr hrR
    (value (ball c R) z) (gradient (ball c R) z) (fun x => -f x)
    (Lp.memLp _) (Lp.memLp _) (Lp.memLp f).neg hw (baseSolution_divergence hR f hf)
  exact ⟨H, fun i => (hH i).1⟩

end
end YangMillsUniqueness.Spatial.NeumannInteriorH2
