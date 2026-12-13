import YangMillsUniqueness.Spatial.DirichletBallDensity
import YangMillsUniqueness.Spatial.SmoothBallMultiplier
import YangMillsUniqueness.Spatial.WeakBallTraceSums
import YangMillsUniqueness.Geometry.NormalBallProjection
import YangMillsUniqueness.Geometry.WeakNormalBallTrace

/-!
# Smooth approximation preserving zero normal trace on a ball

The scalar-matrix normal potential has zero trace and hence a compact
smooth interior approximation. Subtracting the difference between that
approximation and the normal potentials of arbitrary smooth one-form
approximations enforces the boundary condition exactly.
-/

namespace YangMillsUniqueness.Spatial.NormalBallDensity

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare WeakBallTrace SmoothBallMultiplier WeakBallTraceSums
open Geometry.BallTraceEstimate Geometry.NormalBallProjection Geometry.WeakNormalBallTrace
open scoped Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

def normalValue (c : Domain) (r : ℝ) (q : Values (rank := rank) c r) :
    Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  ∑ i, multiply c r (radiusCoordinate c i) (contDiff_radiusCoordinate c i).continuous (q i)

def normalGradient (c : Domain) (r : ℝ) (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  ∑ i, productGradient c r (radiusCoordinate c i) ((contDiff_radiusCoordinate c i).of_le (by simp)) (q i) (D i)

theorem weakGradient_normal (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) :
    WeakGradient (ball c r) (normalValue c r q) (normalGradient c r q D) :=
  weakGradient_sum Finset.univ c hr _ _ (fun i =>
    weakGradient_product c hr (radiusCoordinate c i) (contDiff_radiusCoordinate c i) (q i) (D i) (hw i))

/-- The normal potential's canonical trace is radius times the normal
trace of the one-form. Both sides are actual boundary L2 classes. -/
theorem trace_normal (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) :
    trace c hr (normalValue c r q) (normalGradient c r q D) (weakGradient_normal c hr q D hw) =
      r • normalTrace c hr q D hw := by
  dsimp only [normalValue, normalGradient]
  rw [trace_sum Finset.univ c hr _ _ (fun i =>
      weakGradient_product c hr (radiusCoordinate c i) (contDiff_radiusCoordinate c i) (q i) (D i) (hw i))]
  have ht := fun i => trace_product c hr (radiusCoordinate c i) (contDiff_radiusCoordinate c i)
    (q i) (D i) (hw i)
  simp_rw [ht]
  apply Lp.ext
  have ha := ae_all_iff.mpr (fun i => boundaryMultiply_ae c r (radiusCoordinate c i)
    (contDiff_radiusCoordinate c i).continuous (trace c hr (q i) (D i) (hw i)))
  filter_upwards [lp_sum_ae Finset.univ (fun i => boundaryMultiply c r (radiusCoordinate c i)
    (contDiff_radiusCoordinate c i).continuous (trace c hr (q i) (D i) (hw i))), ha,
    normalTrace_ae c hr q D hw, Lp.coeFn_smul r (normalTrace c hr q D hw)] with θ hsum hall hnormal hsmul
  rw [hsum, hsmul]
  change (∑ i, boundaryMultiply c r (radiusCoordinate c i) (contDiff_radiusCoordinate c i).continuous
    (trace c hr (q i) (D i) (hw i)) θ) = r • normalTrace c hr q D hw θ
  rw [hnormal, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hall i]
  simp only [radiusCoordinate, add_sub_cancel_left, PiLp.smul_apply, smul_eq_mul, smul_smul]

/-- Correct one approximation using two approximations of the same
normal potential. The correction converges strongly to zero in the full
Sobolev graph, including the differentiated-weight term. -/
def correctedApproximation (c : Domain) (r : ℝ) (χ : Domain → ℝ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))}
    {D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))}
    {v : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))}
    {G : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))}
    (A : SmoothApproximation c r q D) (B C : SmoothApproximation c r v G) :
    SmoothApproximation c r q D := by
  let K := subApproximation c r A (multiplyApproximation c r χ hχ (subApproximation c r B C))
  refine ⟨K.field, K.value, K.gradient, K.smooth, K.value_ae, K.gradient_ae, ?_, ?_⟩
  · simpa only [sub_self, map_zero, sub_zero] using K.value_tendsto
  · simpa only [sub_self, productGradient, map_zero, add_zero, sub_zero] using K.gradient_tendsto

/-- Actual full-ball graph approximation whose smooth one-forms satisfy
the normal boundary condition pointwise at every time index. -/
structure NormalApproximation (c : Domain) (r : ℝ)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r) where
  coefficients : ∀ i, SmoothApproximation c r (q i) (D i)
  normal : ∀ n, ∀ x ∈ sphere c r, NormalBallCurrent.normalContraction c
    (fun y i => (coefficients i).field n y) x = 0

/-- Every actual weak Sobolev one-form with zero canonical normal trace
has a constructed smooth approximation preserving that boundary condition
exactly. No normal-preserving density premise is supplied. -/
theorem nonempty_normalApproximation (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) (hν : normalTrace c hr q D hw = 0) :
    Nonempty (NormalApproximation c r q D) := by
  let A := fun i => Classical.choice (nonempty_smoothApproximation c hr (q i) (D i) (hw i))
  let B := sumApproximation Finset.univ c r
    (fun i => multiply c r (radiusCoordinate c i) (contDiff_radiusCoordinate c i).continuous (q i))
    (fun i => productGradient c r (radiusCoordinate c i) ((contDiff_radiusCoordinate c i).of_le (by simp)) (q i) (D i))
    (fun i => multiplyApproximation c r (radiusCoordinate c i) (contDiff_radiusCoordinate c i) (A i))
  have hzero : trace c hr (normalValue c r q) (normalGradient c r q D) (weakGradient_normal c hr q D hw) = 0 := by
    rw [trace_normal c hr q D hw, hν, smul_zero]
  obtain ⟨C⟩ := DirichletBallDensity.nonempty_interiorApproximation c hr (normalValue c r q)
    (normalGradient c r q D) (weakGradient_normal c hr q D hw) hzero
  let H := fun i => correctedApproximation c r (correctionWeight c r i)
    (contDiff_correctionWeight c hr i) (A i) B C.approximation
  refine ⟨⟨H, ?_⟩⟩
  intro n x hx
  have hCx : C.approximation.field n x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have hi := C.supported n hm
    have hb := mem_sphere.mp hx
    exact (ne_of_lt (mem_ball.mp hi)) hb
  have he (i : Fin 4) : (H i).field n x = project c r (fun y j => (A j).field n y) x i := by
    change (A i).field n x - correctionWeight c r i x • (B.field n x - C.approximation.field n x) = _
    rw [hCx, sub_zero]
    rfl
  change (∑ i, (x - c) i • (H i).field n x) = 0
  simp_rw [he]
  exact normalContraction_project c hr (fun y j => (A j).field n y) hx

end
end YangMillsUniqueness.Spatial.NormalBallDensity
