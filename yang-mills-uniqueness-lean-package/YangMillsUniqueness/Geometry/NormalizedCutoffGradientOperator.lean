import YangMillsUniqueness.Geometry.NormalizedCompactFluxOperators

/-! The SAME genuine global cutoff value and gradient are bounded
linear transports of the actual local value and gradient fields.
This proves their strong measurability without a gradient time bound
or a false finite-total-volume assumption on Euclidean space. -/

namespace YangMillsUniqueness.Geometry.NormalizedCutoffGradientOperator
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric SmoothChartTwoFormH1
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {rank : ℕ} {p q : M} {b : Domain} {r : ℝ} (d : NormalizedChartTransitionWindow.Data p q b r)
local notation "w" => NormalizedChartTransitionWindow.window d
variable {χ : Domain → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
  (hχU : tsupport χ⊆(NormalizedChartTransitionWindow.window d).U)
  (hχbound : ∀ x∈(NormalizedChartTransitionWindow.window d).U,‖χ x‖≤1)
  {L : ℝ} (hL : 0≤L) (hdχ : ∀ x∈(NormalizedChartTransitionWindow.window d).U,‖WeakCutoff.scalarGradient χ x‖≤L)

def tensorL : Lp (MatrixFiber rank) 2 (w).sourceMeasure →L[ℝ]
    Lp (CoefficientFiber rank) 2 (volume : Measure Domain) :=
  ∑ m : Fin 4,((HilbertArrayLp.single (V := MatrixFiber rank) m).compLpL 2 (volume : Measure Domain)).comp
    (NormalizedCompactFluxOperators.derivativeOperator d hχ hL hdχ m)

def valueL : Lp (CoefficientFiber rank) 2 (w).sourceMeasure →L[ℝ]
    Lp (CoefficientFiber rank) 2 (volume : Measure Domain) :=
  SupportedScalarExtension.operator (w).open_patch.measurableSet hχ.continuous (by norm_num : (0 : ℝ)≤1) hχbound 2

include hχU in
theorem tensorL_ae (Q : Lp (MatrixFiber rank) 2 (w).sourceMeasure) :
    tensorL d hχ hL hdχ Q =ᵐ[volume] fun x => WithLp.toLp 2 (fun m : Fin 4 => testDerivative χ x m • Q x) := by
  have he : tensorL d hχ hL hdχ Q=HilbertArrayLp.assemble volume 2
      (fun m : Fin 4 => NormalizedCompactFluxOperators.derivativeOperator d hχ hL hdχ m Q) := by
    rw [HilbertArrayLp.assemble_eq_sum]
    simp only [tensorL,sum_apply,ContinuousLinearMap.comp_apply]
  rw [he]
  filter_upwards [HilbertArrayLp.assemble_ae volume 2
      (fun m : Fin 4 => NormalizedCompactFluxOperators.derivativeOperator d hχ hL hdχ m Q),
    ae_all_iff.mpr (fun m => NormalizedCompactFluxOperators.derivativeOperator_ae d hχ hχU hL hdχ m Q)] with x ha hm
  rw [ha]
  exact PiLp.ext hm

include hχU in
theorem valueL_ae (D : Lp (CoefficientFiber rank) 2 (w).sourceMeasure) : valueL d hχ hχbound D =ᵐ[volume]
    fun x => χ x • D x :=
  SupportedScalarExtension.product_ae (w).open_patch.measurableSet hχ.continuous (by norm_num : (0 : ℝ)≤1) hχbound
    (fun x hx => image_eq_zero_of_notMem_tsupport (fun ht => hx (hχU ht))) 2 D

theorem value_eq (F : Fields rank 2 (NormalizedChartTransitionWindow.window d).U) (i k : Fin 4) :
    NormalizedCompactCovariantFlux.cutoffValue d hχ hχU hχbound F i k=
      NormalizedCompactFluxOperators.valueOperator d hχ hχbound (F i k) := by
  apply Lp.ext
  filter_upwards [CompactTwoFormHodge.value_ae (w).open_patch.measurableSet hχ hχU hχbound F i k,
    NormalizedCompactFluxOperators.valueOperator_ae d hχ hχU hχbound (F i k)] with x hv he
  exact hv.trans he.symm

theorem gradient_eq (F : Fields rank 2 (NormalizedChartTransitionWindow.window d).U)
    (D : Gradients rank (NormalizedChartTransitionWindow.window d).U) (i k : Fin 4) :
    NormalizedCompactCovariantFlux.cutoffGradient d hχ hχU hχbound hL hdχ F D i k=
      tensorL d hχ hL hdχ (F i k)+valueL d hχ hχbound (D i k) := by
  apply Lp.ext
  filter_upwards [CompactTwoFormHodge.gradient_ae (w).open_patch.measurableSet hχ hχU hχbound hL hdχ F D i k,
    tensorL_ae d hχ hχU hL hdχ (F i k),valueL_ae d hχ hχU hχbound (D i k),
    Lp.coeFn_add (tensorL d hχ hL hdχ (F i k)) (valueL d hχ hχbound (D i k))] with x hg ht hv ha
  change NormalizedCompactCovariantFlux.cutoffGradient d hχ hχU hχbound hL hdχ F D i k x=_ at hg
  rw [hg,ha]
  change WithLp.toLp 2 (fun m : Fin 4 => testDerivative χ x m • F i k x+χ x • D i k x m)=
    tensorL d hχ hL hdχ (F i k) x+valueL d hχ hχbound (D i k) x
  rw [ht,hv]
  exact PiLp.ext (fun _ => rfl)

theorem stronglyMeasurable_gradient {J : Type*} [MeasurableSpace J]
    (F : J → Fields rank 2 (NormalizedChartTransitionWindow.window d).U)
    (D : J → Gradients rank (NormalizedChartTransitionWindow.window d).U) (i k : Fin 4)
    (hF : StronglyMeasurable (fun t => F t i k)) (hD : StronglyMeasurable (fun t => D t i k)) :
    StronglyMeasurable (fun t => NormalizedCompactCovariantFlux.cutoffGradient d hχ hχU hχbound hL hdχ (F t) (D t) i k) := by
  have hm := ((tensorL d hχ hL hdχ).continuous.comp_stronglyMeasurable hF).add
    ((valueL d hχ hχbound).continuous.comp_stronglyMeasurable hD)
  change StronglyMeasurable (fun t => tensorL d hχ hL hdχ (F t i k)+valueL d hχ hχbound (D t i k)) at hm
  have he : (fun t => NormalizedCompactCovariantFlux.cutoffGradient d hχ hχU hχbound hL hdχ (F t) (D t) i k)=
      fun t => tensorL d hχ hL hdχ (F t i k)+valueL d hχ hχbound (D t i k) :=
    funext (fun t => gradient_eq d hχ hχU hχbound hL hdχ (F t) (D t) i k)
  rwa [←he] at hm

end
end YangMillsUniqueness.Geometry.NormalizedCutoffGradientOperator
