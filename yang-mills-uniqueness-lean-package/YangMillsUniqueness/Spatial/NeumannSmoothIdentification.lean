import YangMillsUniqueness.Spatial.SmoothNeumannHessianEstimate
import YangMillsUniqueness.Geometry.WeakNormalBallGreen
import YangMillsUniqueness.Spatial.NeumannBoundaryData

/-!
# Smooth Neumann fields equal the same constructed energy inverse

The actual smooth Green formula holds against every weak H1 test on the
ball. It identifies each smooth mean-zero Neumann solution with the
already constructed variational inverse. The inverse is a bounded linear
map on L2 forcing, so converging polynomial forcing supplies convergence
of the same weak H1 solution and its retained gradient.
-/

namespace YangMillsUniqueness.Spatial.NeumannSmoothIdentification
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakSobolevClosed SobolevTraceLinear
open NeumannBoundaryData SmoothNeumannHessianEstimate BallPoincare
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {c : Domain} {r : ℝ}

abbrev Value (rank : ℕ) (c : Domain) (r : ℝ) := Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))

def zeroFluxData : Value rank c r →L[ℝ] Data rank c r := (ContinuousLinearMap.id ℝ _).prod 0

def baseInverse (hr : 0 < r) : Value rank c r →L[ℝ] MeanZeroSpace (rank := rank) (ball c r) :=
  (ballInverse hr 0 (by simp)).comp zeroFluxData

theorem baseInverse_apply (hr : 0 < r) (f : Value rank c r) :
    baseInverse hr f = ballInverse hr 0 (by simp) (f,0) := rfl

def baseValue (hr : 0 < r) : Value rank c r →L[ℝ] Value rank c r :=
  (WeakSobolevClosed.value (ball c r)).comp (baseInverse hr)

def baseGradient (hr : 0 < r) : Value rank c r →L[ℝ] Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  (WeakSobolevClosed.gradient (ball c r)).comp (baseInverse hr)

theorem baseInverse_full_spec (hr : 0 < r) (f : Value rank c r)
    (hf : (∫ x, f x ∂domainMeasure (ball c r)) = 0) (w : Space rank c r) :
    inner ℝ (WeakSobolevClosed.gradient (ball c r) (baseInverse hr f)) (graphGradient w) = inner ℝ f (graphValue w) := by
  have hd : compatibility (c := c) (r := r) (f,0) = 0 := by
    simp only [compatibility, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply,
      map_zero, smul_zero, add_zero, integralL_apply, hf]
  have he := ballInverse_full_spec hr 0 (by simp) (f,0) hd w
  simpa only [baseInverse_apply, flux, map_zero, zero_apply, add_zero, load_apply,
    inner_zero_left, mul_zero] using he

theorem norm_baseInverse_le (hr : 0 < r) (f : Value rank c r) :
    ‖baseInverse hr f‖ ≤ (1+(8*r)^2)*‖f‖ := by
  simpa only [baseInverse_apply, norm_zero, mul_zero, add_zero, sub_zero, div_one] using
    norm_ballInverse_data_le hr (0 : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))) (by simp) (f,0)

theorem smooth_variational (hr : 0 < r) (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : ∀ x ∈ sphere c r, (∑ i : Fin 4, (x-c) i • CompactSupportHodge.coordDeriv u i x) = 0)
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hD : D =ᵐ[domainMeasure (ball c r)] coordinateGradient u)
    (f : Value rank c r) (hf : f =ᵐ[domainMeasure (ball c r)] fun x => -laplacian u x)
    (w : Space rank c r) : inner ℝ D (graphGradient w) = inner ℝ f (graphValue w) := by
  have he := WeakNormalBallGreen.integral_inner_divergence c hr (gradientConnection u)
    (fun i => (coordDeriv_smooth hu i).of_le (by simp)) hν (graphValue w) (graphGradient w) (weak_gradient w)
  have hl : inner ℝ D (graphGradient w) =
      ∫ x in ball c r, inner ℝ (WeakNormalBallGreen.coefficientField (gradientConnection u) x) (graphGradient w x) := by
    apply WeakBallGreen.inner_eq_integral_of_ae _ (EventuallyEq.refl _ _)
    exact hD
  have hf' : inner ℝ f (graphValue w) = -(∫ x in ball c r, inner ℝ (graphValue w x) (laplacian u x)) := by
    rw [L2.inner_def]
    calc
      _ = ∫ x in ball c r, -inner ℝ (graphValue w x) (laplacian u x) := by
        apply integral_congr_ae
        filter_upwards [hf] with x hx
        rw [hx,inner_neg_left,real_inner_comm]
      _ = _ := integral_neg _
  rw [hl,hf']
  change (∫ x in ball c r, inner ℝ (graphValue w x) (laplacian u x)) =
    -(∫ x in ball c r, inner ℝ (WeakNormalBallGreen.coefficientField (gradientConnection u) x) (graphGradient w x)) at he
  linarith

theorem unique_baseInverse (hr : 0 < r) (f : Value rank c r)
    (z : MeanZeroSpace (rank := rank) (ball c r))
    (hz : ∀ w : Space rank c r, inner ℝ (WeakSobolevClosed.gradient (ball c r) z) (graphGradient w) =
      inner ℝ f (graphValue w)) : z = baseInverse hr f := by
  change z = ballInverse hr 0 (by simp) (f,0)
  apply inverse_unique (WeakBallPoincare.meanZeroPoincare_ball c hr) (by positivity)
    (SmoothBallSobolev.strongCriticalBound_ball rank c hr) (by positivity) hr 0 (by simp) (f,0)
  intro w
  simpa only [flux, map_zero, zero_apply, add_zero, load_apply,
    inner_zero_left, mul_zero] using hz w

theorem smooth_eq_baseInverse (hr : 0 < r) (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : ∀ x ∈ sphere c r, (∑ i : Fin 4, (x-c) i • CompactSupportHodge.coordDeriv u i x) = 0)
    (q f : Value rank c r) (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hq : q =ᵐ[domainMeasure (ball c r)] u) (hD : D =ᵐ[domainMeasure (ball c r)] coordinateGradient u)
    (hf : f =ᵐ[domainMeasure (ball c r)] fun x => -laplacian u x)
    (hm : (∫ x, q x ∂domainMeasure (ball c r)) = 0) :
    WeakSobolevClosed.ofWeakGradient (ball c r) q D
      (SmoothWeakGradient.weakGradient_congr
        (SmoothWeakGradient.weakGradient_coordinateGradient (hu.of_le (by simp)) _) hq.symm hD.symm) hm =
      baseInverse hr f := by
  apply unique_baseInverse hr f
  intro w
  exact smooth_variational hr u hu hν D hD f hf w

theorem smooth_value_eq_baseValue (hr : 0 < r) (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : ∀ x ∈ sphere c r, (∑ i : Fin 4, (x-c) i • CompactSupportHodge.coordDeriv u i x) = 0)
    (q f : Value rank c r) (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hq : q =ᵐ[domainMeasure (ball c r)] u) (hD : D =ᵐ[domainMeasure (ball c r)] coordinateGradient u)
    (hf : f =ᵐ[domainMeasure (ball c r)] fun x => -laplacian u x)
    (hm : (∫ x, q x ∂domainMeasure (ball c r)) = 0) : q = baseValue hr f :=
  congrArg (WeakSobolevClosed.value (ball c r)) (smooth_eq_baseInverse hr u hu hν q f D hq hD hf hm)

theorem smooth_gradient_eq_baseGradient (hr : 0 < r) (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : ∀ x ∈ sphere c r, (∑ i : Fin 4, (x-c) i • CompactSupportHodge.coordDeriv u i x) = 0)
    (q f : Value rank c r) (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hq : q =ᵐ[domainMeasure (ball c r)] u) (hD : D =ᵐ[domainMeasure (ball c r)] coordinateGradient u)
    (hf : f =ᵐ[domainMeasure (ball c r)] fun x => -laplacian u x)
    (hm : (∫ x, q x ∂domainMeasure (ball c r)) = 0) : D = baseGradient hr f :=
  congrArg (WeakSobolevClosed.gradient (ball c r)) (smooth_eq_baseInverse hr u hu hν q f D hq hD hf hm)

end
end YangMillsUniqueness.Spatial.NeumannSmoothIdentification
