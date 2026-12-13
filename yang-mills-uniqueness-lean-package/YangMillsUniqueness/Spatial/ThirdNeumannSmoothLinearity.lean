import YangMillsUniqueness.Spatial.ThirdNeumannApproximationRange
import YangMillsUniqueness.Spatial.ThirdNeumannIdentification
import YangMillsUniqueness.Spatial.NeumannValueTwelve

/-!
# Actual smooth Neumann differences and lower-order L3 convergence

Ordinary derivatives identify subtraction of the literal smooth Hessian
and Laplacian. The same smooth fields have their L3 values and gradients
identified with the constructed lower-order Neumann maps. Compatible
polynomial forcing convergence therefore already gives strong L3
convergence of these two components, independently of a Hessian bound.
-/

namespace YangMillsUniqueness.Spatial.ThirdNeumannSmoothLinearity
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare CompactSupportHodge CoordinateCurvature
open ThirdNeumannApproximationSmooth ThirdNeumannApproximation
open NeumannSmoothIdentification NeumannHessianOperator
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}

theorem coordDeriv_sub {u v : Domain → MatrixFiber rank}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (i : Fin 4) :
    coordDeriv (u-v) i = coordDeriv u i-coordDeriv v i := by
  funext x
  exact congrArg (fun D : CoefficientFiber rank => D i)
    (BallTraceEstimate.coordinateGradient_sub u v (hu.of_le (by simp)) (hv.of_le (by simp)) x)

theorem second_sub {u v : Domain → MatrixFiber rank}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (i j : Fin 4) :
    coordDeriv (coordDeriv (u-v) i) j = coordDeriv (coordDeriv u i) j-coordDeriv (coordDeriv v i) j := by
  rw [coordDeriv_sub hu hv i,coordDeriv_sub (SmoothNeumannHessianEstimate.coordDeriv_smooth hu i)
    (SmoothNeumannHessianEstimate.coordDeriv_smooth hv i) j]

theorem laplacian_sub {u v : Domain → MatrixFiber rank}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    SmoothNeumannHessianEstimate.laplacian (u-v) =
      SmoothNeumannHessianEstimate.laplacian u-SmoothNeumannHessianEstimate.laplacian v := by
  funext x
  change (∑ i : Fin 4, coordDeriv (coordDeriv (u-v) i) i x) = _
  simp only [second_sub hu hv,Pi.sub_apply,Finset.sum_sub_distrib]
  rfl

theorem smoothHessian_sub {u v : Domain → MatrixFiber rank}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    smoothHessian (r := r) (u-v) (hu.sub hv) = smoothHessian u hu-smoothHessian v hv := by
  apply Lp.ext
  filter_upwards [smoothHessian_ae (r := r) (u-v) (hu.sub hv),smoothHessian_ae (r := r) u hu,
    smoothHessian_ae (r := r) v hv,Lp.coeFn_sub (smoothHessian (r := r) u hu) (smoothHessian (r := r) v hv)]
    with x huv hux hvx hs
  rw [huv,hs]
  simp only [Pi.sub_apply]
  rw [hux,hvx]
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  exact congrFun (second_sub hu hv i j) x

theorem smoothValue_eq_valueThree (hr : 0 < r) (u : Domain → MatrixFiber rank)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hm : (∫ x in ball (0 : Domain) r, u x) = 0)
    (hν : ∀ x ∈ sphere (0 : Domain) r, (∑ i : Fin 4, (x-0) i • coordDeriv u i x) = 0)
    (f : Forcing rank r)
    (hf : f.val =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => -SmoothNeumannHessianEstimate.laplacian u x) :
    smoothValue (r := r) u hu = NeumannValueTwelve.valueThree hr f := by
  have he := energy_eq_baseInverse hr u hu hm hν f.val hf
  have hv : valueTwo (r := r) u hu = baseValue hr f.val :=
    congrArg (WeakSobolevClosed.value (ball (0 : Domain) r)) he
  have ha := NeumannValueTwelve.valueThree_ae hr f
  rw [← hv] at ha
  exact Lp.ext ((smoothValue_ae (r := r) u hu).trans ((valueTwo_ae (r := r) u hu).symm.trans ha.symm))

theorem smoothGradient_eq_gradientThree (hr : 0 < r) (u : Domain → MatrixFiber rank)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hm : (∫ x in ball (0 : Domain) r, u x) = 0)
    (hν : ∀ x ∈ sphere (0 : Domain) r, (∑ i : Fin 4, (x-0) i • coordDeriv u i x) = 0)
    (f : Forcing rank r)
    (hf : f.val =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => -SmoothNeumannHessianEstimate.laplacian u x) :
    smoothGradient (r := r) u hu = NeumannValueTwelve.gradientThree hr f := by
  have he := energy_eq_baseInverse hr u hu hm hν f.val hf
  have hv : gradientTwo (r := r) u hu = baseGradient hr f.val :=
    congrArg (WeakSobolevClosed.gradient (ball (0 : Domain) r)) he
  have ha := NeumannValueTwelve.gradientThree_ae hr f
  rw [← hv] at ha
  exact Lp.ext ((smoothGradient_ae (r := r) u hu).trans ((gradientTwo_ae (r := r) u hu).symm.trans ha.symm))

variable {f : Source rank r} (A : Approximation f)

theorem value_tendsto (hr : 0 < r) (hf : (∫ x, f x ∂domainMeasure (ball (0 : Domain) r)) = 0) :
    Tendsto (fun n => smoothValue (r := r) (A.field n) (A.smooth n)) atTop
      (𝓝 (NeumannValueTwelve.valueThree hr (compatibleSource f hf))) := by
  have he (n : ℕ) : smoothValue (r := r) (A.field n) (A.smooth n) =
      NeumannValueTwelve.valueThree hr (A.sourceForcing n) :=
    smoothValue_eq_valueThree hr (A.field n) (A.smooth n) (A.mean n) (A.normal n) _
      ((lowerSource_ae (A.source n)).trans (A.source_ae n))
  simp_rw [he]
  exact ((NeumannValueTwelve.valueThree hr).continuous.tendsto _).comp (A.sourceForcing_tendsto hf)

theorem gradient_tendsto (hr : 0 < r) (hf : (∫ x, f x ∂domainMeasure (ball (0 : Domain) r)) = 0) :
    Tendsto (fun n => smoothGradient (r := r) (A.field n) (A.smooth n)) atTop
      (𝓝 (NeumannValueTwelve.gradientThree hr (compatibleSource f hf))) := by
  have he (n : ℕ) : smoothGradient (r := r) (A.field n) (A.smooth n) =
      NeumannValueTwelve.gradientThree hr (A.sourceForcing n) :=
    smoothGradient_eq_gradientThree hr (A.field n) (A.smooth n) (A.mean n) (A.normal n) _
      ((lowerSource_ae (A.source n)).trans (A.source_ae n))
  simp_rw [he]
  exact ((NeumannValueTwelve.gradientThree hr).continuous.tendsto _).comp (A.sourceForcing_tendsto hf)

end
end YangMillsUniqueness.Spatial.ThirdNeumannSmoothLinearity
