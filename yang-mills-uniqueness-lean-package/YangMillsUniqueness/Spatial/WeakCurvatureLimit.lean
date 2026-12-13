import YangMillsUniqueness.Spatial.WeakCurl
import YangMillsUniqueness.Analysis.FiniteMeasureLp
import YangMillsUniqueness.Analysis.BilinearLimit

/-!
# Strong closure of the actual distributional curvature equation

Strong L2 convergence of connections makes their commutator tensors
converge strongly in L1. Together with strong L2 curvature convergence,
this passes every actual compact smooth exterior test to the limit.
No full weak gradient of the connections is assumed.
-/

namespace YangMillsUniqueness.Spatial.WeakExterior

noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball_limit (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {c : Domain} {r : ℝ}

theorem WeakCurvature.congr {U : Set Domain} {a b : Domain → CoefficientFiber rank}
    {F E : Domain → HilbertCurvature.TensorFiber rank} (h : WeakCurvature U a F)
    (ha : a =ᵐ[domainMeasure U] b) (hF : F =ᵐ[domainMeasure U] E) : WeakCurvature U b E := by
  apply WeakCurl.congr h ha
  filter_upwards [ha, hF] with x hx hy
  rw [hx, hy]

def bracketOne : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) →L[ℝ]
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) →L[ℝ]
      Lp (HilbertCurvature.TensorFiber rank) 1 (domainMeasure (ball c r)) :=
  HilbertCurvature.bracketBilin.holderL (domainMeasure (ball c r)) 2 2 1

theorem bracketOne_ae (a b : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    bracketOne a b =ᵐ[domainMeasure (ball c r)] fun x => HilbertCurvature.bracketFiber (a x) (b x) :=
  (HilbertCurvature.bracketBilin (rank := rank)).coeFn_holder (r := 1) a b

def curlRemainder (a : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r))) :
    Lp (HilbertCurvature.TensorFiber rank) 1 (domainMeasure (ball c r)) :=
  FiniteMeasureLp.twoToOne (domainMeasure (ball c r)) F - bracketOne a a

theorem curlRemainder_ae (a : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r))) :
    curlRemainder a F =ᵐ[domainMeasure (ball c r)]
      fun x => F x - HilbertCurvature.bracketFiber (a x) (a x) := by
  filter_upwards [Lp.coeFn_sub (FiniteMeasureLp.twoToOne (domainMeasure (ball c r)) F) (bracketOne a a),
    FiniteMeasureLp.twoToOne_ae (domainMeasure (ball c r)) F, bracketOne_ae a a] with x hx hf hb
  change (FiniteMeasureLp.twoToOne (domainMeasure (ball c r)) F - bracketOne a a :
    Lp (HilbertCurvature.TensorFiber rank) 1 (domainMeasure (ball c r))) x = _
  rw [hx]
  change FiniteMeasureLp.twoToOne (domainMeasure (ball c r)) F x - bracketOne a a x = _
  rw [hf, hb]

/-- Nonlinear curvature closedness is proved through actual L1 products,
not supplied as a curvature-identification or product-limit premise. -/
theorem weakCurvature_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {a : ι → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))}
    {F : ι → Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r))}
    {a₀ : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))}
    {F₀ : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r))}
    (hcurv : ∀ᶠ n in l, WeakCurvature (ball c r) (a n) (F n))
    (ha : Tendsto a l (𝓝 a₀)) (hF : Tendsto F l (𝓝 F₀)) :
    WeakCurvature (ball c r) a₀ F₀ := by
  have hrem : Tendsto (fun n => curlRemainder (a n) (F n)) l (𝓝 (curlRemainder a₀ F₀)) :=
    (((FiniteMeasureLp.twoToOne (domainMeasure (ball c r))).continuous.tendsto F₀).comp hF).sub
      (BilinearLimit.tendsto bracketOne ha ha)
  have hc : ∀ᶠ n in l,
      WeakCurl (ball c r) (FiniteMeasureLp.twoToOne (domainMeasure (ball c r)) (a n))
        (curlRemainder (a n) (F n)) := by
    filter_upwards [hcurv] with n hn
    exact WeakCurl.congr hn (FiniteMeasureLp.twoToOne_ae (domainMeasure (ball c r)) (a n)).symm
      (curlRemainder_ae (a n) (F n)).symm
  exact (weakCurl_of_tendsto hc
    (((FiniteMeasureLp.twoToOne (domainMeasure (ball c r))).continuous.tendsto a₀).comp ha) hrem).congr
      (FiniteMeasureLp.twoToOne_ae (domainMeasure (ball c r)) a₀) (curlRemainder_ae a₀ F₀)

end
end YangMillsUniqueness.Spatial.WeakExterior
