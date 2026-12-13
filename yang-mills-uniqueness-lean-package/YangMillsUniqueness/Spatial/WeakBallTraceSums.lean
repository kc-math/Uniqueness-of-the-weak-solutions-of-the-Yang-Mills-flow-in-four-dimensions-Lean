import YangMillsUniqueness.Spatial.WeakBallTrace

/-!
# Finite sums in the actual weak Sobolev graph and its trace

Smooth approximations are summed together with their actual gradients.
Strong graph convergence proves the weak derivative identity, and the
canonical boundary limits prove additivity of trace.
-/

namespace YangMillsUniqueness.Spatial.WeakBallTraceSums

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare WeakBallTrace Geometry.BallTraceEstimate
open scoped Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance ballFinite (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ}

theorem lp_sum_ae {ι Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {μ : Measure Ω} (s : Finset ι) (v : ι → Lp V 2 μ) :
    ((∑ i ∈ s, v i) : Lp V 2 μ) =ᵐ[μ] fun x => ∑ i ∈ s, v i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero V 2 μ] with x hx
    exact hx
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (v i) (∑ j ∈ s, v j), ih] with x hx hy
    simp only [hx, Pi.add_apply, hy]

def subApproximation (c : Domain) (r : ℝ)
    {q q' : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))}
    {D D' : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))}
    (A : SmoothApproximation c r q D) (B : SmoothApproximation c r q' D') :
    SmoothApproximation c r (q - q') (D - D') where
  field n := A.field n - B.field n
  value n := A.value n - B.value n
  gradient n := A.gradient n - B.gradient n
  smooth n := (A.smooth n).sub (B.smooth n)
  value_ae n := (Lp.coeFn_sub (A.value n) (B.value n)).trans ((A.value_ae n).sub (B.value_ae n))
  gradient_ae n := by
    filter_upwards [Lp.coeFn_sub (A.gradient n) (B.gradient n), A.gradient_ae n, B.gradient_ae n]
      with x hx hy hz
    rw [coordinateGradient_sub (A.field n) (B.field n)
      ((A.smooth n).of_le (by simp)) ((B.smooth n).of_le (by simp))]
    simp only [hx, Pi.sub_apply, hy, hz]
  value_tendsto := A.value_tendsto.sub B.value_tendsto
  gradient_tendsto := A.gradient_tendsto.sub B.gradient_tendsto

theorem coordinateGradient_sum {ι : Type*} (s : Finset ι)
    (f : ι → Domain → MatrixFiber rank) (hf : ∀ i, ContDiff ℝ 1 (f i)) (x : Domain) :
    coordinateGradient (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, coordinateGradient (f i) x := by
  apply PiLp.ext
  intro j
  have he : (∑ i ∈ s, coordinateGradient (f i) x) j =
      ∑ i ∈ s, coordinateGradient (f i) x j :=
    map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j) _ _
  rw [he, SmoothWeakGradient.coordinateGradient_apply,
    fderiv_fun_sum (fun i _ => (hf i).differentiable (by norm_num) x), sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [SmoothWeakGradient.coordinateGradient_apply]

def sumApproximation {ι : Type*} [Fintype ι] (s : Finset ι) (c : Domain) (r : ℝ)
    (q : ι → Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : ι → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (A : ∀ i, SmoothApproximation c r (q i) (D i)) :
    SmoothApproximation c r (∑ i ∈ s, q i) (∑ i ∈ s, D i) where
  field n x := ∑ i ∈ s, (A i).field n x
  value n := ∑ i ∈ s, (A i).value n
  gradient n := ∑ i ∈ s, (A i).gradient n
  smooth n := ContDiff.sum (fun i _ => (A i).smooth n)
  value_ae n := by
    filter_upwards [lp_sum_ae s (fun i => (A i).value n), ae_all_iff.mpr (fun i => (A i).value_ae n)]
      with x hx hall
    rw [hx]
    exact Finset.sum_congr rfl fun i _ => hall i
  gradient_ae n := by
    filter_upwards [lp_sum_ae s (fun i => (A i).gradient n), ae_all_iff.mpr (fun i => (A i).gradient_ae n)]
      with x hx hall
    rw [hx, coordinateGradient_sum s (fun i => (A i).field n) (fun i => ((A i).smooth n).of_le (by simp))]
    exact Finset.sum_congr rfl fun i _ => hall i
  value_tendsto := tendsto_finsetSum s (fun i _ => (A i).value_tendsto)
  gradient_tendsto := tendsto_finsetSum s (fun i _ => (A i).gradient_tendsto)

theorem weakGradient_sum {ι : Type*} [Fintype ι] (s : Finset ι) (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : ι → Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : ι → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) :
    WeakGradient (ball c r) ((∑ i ∈ s, q i) : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
      ((∑ i ∈ s, D i) : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) := by
  let A := fun i => Classical.choice (nonempty_smoothApproximation c hr (q i) (D i) (hw i))
  let B := sumApproximation s c r q D A
  apply WeakSobolevClosed.weakGradient_of_L2_tendsto (ball c r) B.value B.gradient _
    B.value_tendsto B.gradient_tendsto
  intro n
  exact SmoothWeakGradient.weakGradient_congr
    (SmoothWeakGradient.weakGradient_coordinateGradient ((B.smooth n).of_le (by simp)) _)
    (B.value_ae n).symm (B.gradient_ae n).symm

theorem trace_sum {ι : Type*} [Fintype ι] (s : Finset ι) (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : ι → Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : ι → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) :
    trace c hr (∑ i ∈ s, q i) (∑ i ∈ s, D i) (weakGradient_sum s c hr q D hw) =
      ∑ i ∈ s, trace c hr (q i) (D i) (hw i) := by
  let A := fun i => Classical.choice (nonempty_smoothApproximation c hr (q i) (D i) (hw i))
  let B := sumApproximation s c r q D A
  have he (n : ℕ) : B.boundary n = ∑ i ∈ s, (A i).boundary n := by
    have hb : B.boundary n =ᵐ[sphereMeasure] fun θ => B.field n (c + r • θ.1) :=
      smoothTrace_coe_ae c r (B.field n) ((B.smooth n).of_le (by simp))
    have ha (i : ι) : (A i).boundary n =ᵐ[sphereMeasure] fun θ => (A i).field n (c + r • θ.1) :=
      smoothTrace_coe_ae c r ((A i).field n) (((A i).smooth n).of_le (by simp))
    apply Lp.ext
    filter_upwards [hb, lp_sum_ae s (fun i => (A i).boundary n), ae_all_iff.mpr ha] with θ hθ hsum hall
    rw [hθ, hsum]
    change (∑ i ∈ s, (A i).field n (c + r • θ.1)) = _
    exact (Finset.sum_congr rfl fun i _ => hall i).symm
  have hlim := tendsto_finsetSum s fun i _ => trace_isTrace c hr (q i) (D i) (hw i) (A i)
  exact tendsto_nhds_unique (trace_isTrace c hr _ _ (weakGradient_sum s c hr q D hw) B)
    (hlim.congr' (Eventually.of_forall fun n => (he n).symm))

end
end YangMillsUniqueness.Spatial.WeakBallTraceSums
