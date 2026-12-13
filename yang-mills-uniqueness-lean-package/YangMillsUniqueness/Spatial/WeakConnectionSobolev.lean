import YangMillsUniqueness.Spatial.WeakBallCritical
import YangMillsUniqueness.Spatial.HilbertArrayContinuity
import YangMillsUniqueness.Spatial.WeakCurl
import YangMillsUniqueness.Analysis.BilinearLimit

/-!
# Actual H1 physical connections and critical smooth approximation

Each physical coefficient has its genuine distributional L2 gradient.
The ball Sobolev theorem supplies the critical L4 class. Its curvature
is the actual curl-plus-commutator polynomial in L2, and smooth graph
approximation converges strongly in both the critical connection norm
and the curvature norm. No Coulomb condition is imposed on the source.
-/

namespace YangMillsUniqueness.Spatial.WeakConnectionSobolev

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}

def valueTwo (q : Values (rank := rank) c r) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) := HilbertArrayLp.assemble _ 2 q

theorem valueTwo_ae (q : Values (rank := rank) c r) :
    valueTwo q =ᵐ[domainMeasure (ball c r)] coefficientField q := HilbertArrayLp.assemble_ae _ 2 q

def valueFour (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) :
    Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)) :=
  HilbertArrayLp.assemble _ 4 (fun i => WeakBallCritical.valueFour c hr (q i) (D i) (hw i))

theorem valueFour_ae (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) :
    valueFour c hr q D hw =ᵐ[domainMeasure (ball c r)] coefficientField q := by
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball c r)) 4
      (fun i => WeakBallCritical.valueFour c hr (q i) (D i) (hw i)),
    ae_all_iff.mpr (fun i => WeakBallCritical.valueFour_ae c hr (q i) (D i) (hw i))] with x hx hall
  change valueFour c hr q D hw x = _ at hx
  rw [hx]
  exact PiLp.ext hall

def curvature (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) :
    Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r)) :=
  HilbertCurvature.curvature (valueFour c hr q D hw) D

/-- The constructed L2 polynomial represents genuine distributional curvature. -/
theorem weakCurvature (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) :
    WeakExterior.WeakCurvature (ball c r) (valueTwo q) (curvature c hr q D hw) := by
  have hgrad (k : Fin 4) : WeakGradient (ball c r) (fun x => valueTwo q x k) (D k) := by
    apply SmoothWeakGradient.weakGradient_congr (hw k) _ (Filter.EventuallyEq.rfl)
    filter_upwards [valueTwo_ae q] with x hx
    exact (congrArg (fun v : CoefficientFiber rank => v k) hx).symm
  apply (WeakExterior.weakCurl_of_component_gradients (valueTwo q) (fun k => D k) hgrad).congr
    Filter.EventuallyEq.rfl
  filter_upwards [HilbertCurvature.curvature_ae_components (valueFour c hr q D hw) D,
    valueTwo_ae q, valueFour_ae c hr q D hw] with x hF htwo hfour
  ext i j
  change D j x i - D i x j = curvature c hr q D hw x i j -
    ⁅valueTwo q x i, valueTwo q x j⁆
  change ∀ i j, curvature c hr q D hw x i j = _ at hF
  rw [hF i j, htwo, hfour]
  abel

theorem tendsto_curlTensor {ι : Type*} {l : Filter ι}
    {D : ι → Gradients (rank := rank) c r} {D₀ : Gradients (rank := rank) c r}
    (hD : ∀ i, Tendsto (fun n => D n i) l (𝓝 (D₀ i))) :
    Tendsto (fun n => HilbertCurvature.curlTensor (D n)) l (𝓝 (HilbertCurvature.curlTensor D₀)) := by
  apply HilbertArrayLp.tendsto_assemble
  intro i
  apply HilbertArrayLp.tendsto_assemble
  intro j
  exact (((WeakSobolevClosed.coefficientProjection (ball c r) i).continuous.tendsto _).comp (hD j)).sub
    (((WeakSobolevClosed.coefficientProjection (ball c r) j).continuous.tendsto _).comp (hD i))

theorem tendsto_curvature {ι : Type*} {l : Filter ι}
    {a : ι → Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))}
    {a₀ : Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))}
    {D : ι → Gradients (rank := rank) c r} {D₀ : Gradients (rank := rank) c r}
    (ha : Tendsto a l (𝓝 a₀)) (hD : ∀ i, Tendsto (fun n => D n i) l (𝓝 (D₀ i))) :
    Tendsto (fun n => HilbertCurvature.curvature (a n) (D n)) l (𝓝 (HilbertCurvature.curvature a₀ D₀)) :=
  (tendsto_curlTensor hD).add (BilinearLimit.tendsto (HilbertCurvature.bracket _) ha ha)

structure SmoothApproximation (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) where
  field : ℕ → MatrixConnection rank
  smooth : ∀ n i, ContDiff ℝ (⊤ : ℕ∞) (fun x => field n x i)
  two : ℕ → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))
  four : ℕ → Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))
  gradient : ℕ → Gradients (rank := rank) c r
  two_ae : ∀ n, two n =ᵐ[domainMeasure (ball c r)] fun x => WithLp.toLp 2 (field n x)
  four_ae : ∀ n, four n =ᵐ[domainMeasure (ball c r)] fun x => WithLp.toLp 2 (field n x)
  gradient_ae : ∀ n i, gradient n i =ᵐ[domainMeasure (ball c r)]
    BallPoincare.coordinateGradient (fun x => field n x i)
  two_tendsto : Tendsto two atTop (𝓝 (valueTwo q))
  four_tendsto : Tendsto four atTop (𝓝 (valueFour c hr q D hw))
  gradient_tendsto : ∀ i, Tendsto (fun n => gradient n i) atTop (𝓝 (D i))

theorem nonempty_smoothApproximation (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) : Nonempty (SmoothApproximation c hr q D hw) := by
  classical
  let B (i : Fin 4) := Classical.choice (WeakBallCritical.nonempty_criticalApproximation c hr (q i) (D i) (hw i))
  refine ⟨{ field := fun n x i => (B i).field n x
            smooth := fun n i => (B i).smooth n
            two := fun n => HilbertArrayLp.assemble _ 2 (fun i => (B i).value n)
            four := fun n => HilbertArrayLp.assemble _ 4 (fun i => (B i).four n)
            gradient := fun n i => (B i).gradient n
            two_ae := ?_
            four_ae := ?_
            gradient_ae := fun n i => (B i).gradient_ae n
            two_tendsto := HilbertArrayLp.tendsto_assemble _ 2 (fun i => (B i).value_tendsto)
            four_tendsto := HilbertArrayLp.tendsto_assemble _ 4 (fun i => (B i).four_tendsto)
            gradient_tendsto := fun i => (B i).gradient_tendsto }⟩
  · intro n
    filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball c r)) 2 (fun i => (B i).value n),
      ae_all_iff.mpr (fun i => (B i).value_ae n)] with x hx hall
    rw [hx]
    exact PiLp.ext hall
  · intro n
    filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball c r)) 4 (fun i => (B i).four n),
      ae_all_iff.mpr (fun i => (B i).four_ae n)] with x hx hall
    rw [hx]
    exact PiLp.ext hall

end
end YangMillsUniqueness.Spatial.WeakConnectionSobolev
