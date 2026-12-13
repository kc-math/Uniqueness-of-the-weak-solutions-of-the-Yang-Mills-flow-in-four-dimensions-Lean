import YangMillsUniqueness.Spatial.NonlinearChartSobolev
import YangMillsUniqueness.Gauge.SobolevGroupGauge
import YangMillsUniqueness.Spatial.OrthogonalConnectionTransform

/-!
# Proper Sobolev gauges and first-order connection laws in actual charts

The same rough proper-group gauge has a constructed W1,2 representative
on the open chart patch. The physical and transformed connections are
pulled back as one-forms, using the same actual Jacobian action as the
weak gauge derivative. Their literal gauge equation is derived.
No Coulomb invariance or manifold/Struwe realization is assumed.
-/

namespace YangMillsUniqueness.Gauge.ChartSobolevGauge
noncomputable section
open MeasureTheory Geometry Spatial Set Filter Metric
open WeakCoulombAlignment NonlinearChartMeasure NonlinearChartDifferential
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

structure OnDomain (G : ClosedMatrixGroup rank) (U : Set Domain) where
  value : ClosedGroupLogarithmLp.Value (μ := domainMeasure U) G
  derivative : Lp (CoefficientFiber rank) 2 (domainMeasure U)
  weak_gradient : WeakGradient U value.val derivative

namespace OnDomain
variable {G : ClosedMatrixGroup rank} {U : Set Domain}

def orthogonalValue (R : OnDomain G U) : OrthogonalCoefficientAction.Value (rank := rank) (μ := domainMeasure U) :=
  ⟨R.value.val, R.value.property.mono fun _ hx => G.orthogonal _ hx⟩

def gauged [IsFiniteMeasure (domainMeasure U)] (R : OnDomain G U)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) : Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  OrthogonalConnectionTransform.gauged R.orthogonalValue A R.derivative

theorem gauged_ae [IsFiniteMeasure (domainMeasure U)] (R : OnDomain G U)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) : ∀ᵐ x ∂domainMeasure U, ∀ i,
    R.gauged A x i = MatrixFiber.transpose (R.value.val x) * R.derivative x i +
      MatrixFiber.transpose (R.value.val x) * A x i * R.value.val x :=
  OrthogonalConnectionTransform.gauged_ae R.orthogonalValue A R.derivative
end OnDomain

theorem action_firstOrder (L : Domain →L[ℝ] Domain) (S : MatrixFiber rank) (A a : CoefficientFiber rank) :
    action L (GaugeGradientBound.firstOrder S A a) = GaugeGradientBound.firstOrder S (action L A) (action L a) := by
  ext i
  change (∑ b : Fin 4, (L (EuclideanSpace.single i 1)) b • (S * a b - A b * S)) =
    S * (∑ b : Fin 4, (L (EuclideanSpace.single i 1)) b • a b) -
      (∑ b : Fin 4, (L (EuclideanSpace.single i 1)) b • A b) * S
  change (∑ b : Fin 4, (L (EuclideanSpace.single i 1)) b •
    (Reuse.realMultiplication S (a b) - Reuse.realMultiplication.flip S (A b))) =
    Reuse.realMultiplication S (∑ b : Fin 4, (L (EuclideanSpace.single i 1)) b • a b) -
      Reuse.realMultiplication.flip S (∑ b : Fin 4, (L (EuclideanSpace.single i 1)) b • A b)
  simp only [smul_sub, Finset.sum_sub_distrib, map_sum, map_smul]

theorem action_gauged (L : Domain →L[ℝ] Domain) (S : MatrixFiber rank) (A D : CoefficientFiber rank) :
    action L (WithLp.toLp 2 (fun i => MatrixFiber.transpose S * D i + MatrixFiber.transpose S * A i * S)) =
      WithLp.toLp 2 (fun i => MatrixFiber.transpose S * action L D i + MatrixFiber.transpose S * action L A i * S) := by
  ext i
  change (∑ b : Fin 4, (L (EuclideanSpace.single i 1)) b •
    (Reuse.realMultiplication (MatrixFiber.transpose S) (D b) +
      Reuse.realMultiplication.flip S (Reuse.realMultiplication (MatrixFiber.transpose S) (A b)))) =
    Reuse.realMultiplication (MatrixFiber.transpose S) (∑ b : Fin 4, (L (EuclideanSpace.single i 1)) b • D b) +
      Reuse.realMultiplication.flip S (Reuse.realMultiplication (MatrixFiber.transpose S)
        (∑ b : Fin 4, (L (EuclideanSpace.single i 1)) b • A b))
  simp only [smul_add, Finset.sum_add_distrib, map_sum, map_smul]

variable (w : Window) {G : ClosedMatrixGroup rank} {c : Domain} {r : ℝ}
  (hw : w.image ⊆ ball c r)

def pull (hr : 0 < r) (R : SobolevGroupGauge.Data G c r) : OnDomain G w.U where
  value := ⟨NonlinearChartSobolev.valueL w hw R.value.val, by
    filter_upwards [NonlinearChartSobolev.valueL_ae w hw R.value.val,
      (NonlinearChartRestriction.quasiFrom w (NonlinearChartSobolev.image_measure_le w hw)).ae R.value.property]
      with x he hg
    rw [he]
    exact hg⟩
  derivative := NonlinearChartSobolev.gradientL w hw R.derivative
  weak_gradient := NonlinearChartSobolev.weakGradient_pull w hw hr R.value.val R.derivative R.weak_gradient

theorem pull_value_ae (hr : 0 < r) (R : SobolevGroupGauge.Data G c r) :
    (pull w hw hr R).value.val =ᵐ[w.sourceMeasure] fun x => R.value.val (point w.chart x) :=
  NonlinearChartSobolev.valueL_ae w hw R.value.val

theorem pull_derivative_ae (hr : 0 < r) (R : SobolevGroupGauge.Data G c r) :
    (pull w hw hr R).derivative =ᵐ[w.sourceMeasure]
      fun x => action (fderiv ℝ w.chart x) (R.derivative (point w.chart x)) :=
  NonlinearChartSobolev.gradientL_ae w hw R.derivative

/-- The same covector action as the weak derivative, on actual L2
connection coefficients; this includes every Jacobian factor. -/
def oneFormL : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) →L[ℝ]
    Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  NonlinearChartSobolev.gradientL w hw

theorem oneFormL_ae (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    oneFormL w hw A =ᵐ[w.sourceMeasure] fun x => action (fderiv ℝ w.chart x) (A (point w.chart x)) :=
  NonlinearChartSobolev.gradientL_ae w hw A

theorem pull_firstOrder (hr : 0 < r) (R : SobolevGroupGauge.Data G c r)
    (A a : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (he : R.derivative =ᵐ[domainMeasure (ball c r)]
      fun x => GaugeGradientBound.firstOrder (R.value.val x) (A x) (a x)) :
    (pull w hw hr R).derivative =ᵐ[w.sourceMeasure] fun x =>
      GaugeGradientBound.firstOrder ((pull w hw hr R).value.val x) (oneFormL w hw A x) (oneFormL w hw a x) := by
  filter_upwards [pull_derivative_ae w hw hr R, pull_value_ae w hw hr R,
    oneFormL_ae w hw A, oneFormL_ae w hw a,
    (NonlinearChartRestriction.quasiFrom w (NonlinearChartSobolev.image_measure_le w hw)).ae he]
    with x hd hv hA ha hrel
  rw [hd, hv, hA, ha, hrel, action_firstOrder]

/-- The constructed weak gauge action commutes with the actual nonlinear
coordinate pullback of physical one-forms. -/
theorem pull_gauged (hr : 0 < r) (R : SobolevGroupGauge.Data G c r)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    letI : IsFiniteMeasure (domainMeasure w.U) := w.source_finite
    (pull w hw hr R).gauged (oneFormL w hw A) = oneFormL w hw (R.gauged A) := by
  letI : IsFiniteMeasure (domainMeasure w.U) := w.source_finite
  apply Lp.ext
  filter_upwards [(pull w hw hr R).gauged_ae (oneFormL w hw A),
    pull_value_ae w hw hr R, pull_derivative_ae w hw hr R, oneFormL_ae w hw A,
    oneFormL_ae w hw (R.gauged A),
    (NonlinearChartRestriction.quasiFrom w (NonlinearChartSobolev.image_measure_le w hw)).ae (R.gauged_ae A)]
    with x hg hv hd hA hrel hsource
  have hs : R.gauged A (point w.chart x) = WithLp.toLp 2 (fun i =>
      MatrixFiber.transpose (R.value.val (point w.chart x)) * R.derivative (point w.chart x) i +
        MatrixFiber.transpose (R.value.val (point w.chart x)) * A (point w.chart x) i * R.value.val (point w.chart x)) := by
    ext i
    exact hsource i
  rw [hrel, hs, action_gauged]
  ext i
  rw [hg i, hv, hd, hA]

/-- A genuine smaller coordinate ball carries the original proper-group
Sobolev gauge data type used by the static/Struwe source constructors. -/
def pullBall (hr : 0 < r) (R : SobolevGroupGauge.Data G c r) (c' : Domain) (r' : ℝ)
    (hB : ball c' r' ⊆ w.U) : SobolevGroupGauge.Data G c' r' := by
  let w' : Window := { w with
    U := ball c' r'
    open_patch := isOpen_ball
    patch_compact := hB.trans w.patch_compact }
  have hw' : w'.image ⊆ ball c r := by
    rintro _ ⟨x, hx, rfl⟩
    exact hw ⟨x, hB hx, rfl⟩
  let Q := pull w' hw' hr R
  exact ⟨Q.value, Q.derivative, Q.weak_gradient⟩

/-- Lie-valued connection coefficients stay in the actual Lie algebra
under the covector action, by its literal real linear combination. -/
theorem oneFormL_mem_lie (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hA : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, A x i ∈ G.lie) :
    ∀ᵐ x ∂w.sourceMeasure, ∀ i, oneFormL w hw A x i ∈ G.lie := by
  filter_upwards [oneFormL_ae w hw A,
    (NonlinearChartRestriction.quasiFrom w (NonlinearChartSobolev.image_measure_le w hw)).ae hA]
    with x he hx
  intro i
  rw [he, action_apply]
  exact G.lie.sum_mem fun b _ => G.lie.smul_mem _ (hx b)

end
end YangMillsUniqueness.Gauge.ChartSobolevGauge
