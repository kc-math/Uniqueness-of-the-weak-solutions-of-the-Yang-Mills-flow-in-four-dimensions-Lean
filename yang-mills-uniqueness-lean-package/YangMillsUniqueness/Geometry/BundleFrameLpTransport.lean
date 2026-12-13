import YangMillsUniqueness.Spatial.CompactChartOperator
import YangMillsUniqueness.Spatial.NonlinearChartDifferential
import Mathlib.Topology.VectorBundle.Basic

/-! Actual bounded L2 changes of bundle frame, combined with the
one-form Jacobian pullback. Compact operator bounds are derived from
the genuine bundle transition maps, rather than supplied as estimates. -/

namespace YangMillsUniqueness.Geometry.BundleFrameLpTransport
noncomputable section
open Bundle MeasureTheory Set Filter Spatial Spatial.WeakCoulombAlignment
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

private def actionLinear (R : MatrixFiber rank →L[ℝ] MatrixFiber rank) : CoefficientFiber rank →ₗ[ℝ] CoefficientFiber rank where
  toFun A := WithLp.toLp 2 (fun i => R (A i))
  map_add' A C := by ext i; exact map_add R (A i) (C i)
  map_smul' c A := by ext i; exact map_smul R c (A i)

def actionL (R : MatrixFiber rank →L[ℝ] MatrixFiber rank) : CoefficientFiber rank →L[ℝ] CoefficientFiber rank :=
  (actionLinear R).toContinuousLinearMap

theorem actionL_apply (R : MatrixFiber rank →L[ℝ] MatrixFiber rank) (A : CoefficientFiber rank) (i : Fin 4) :
    actionL R A i = R (A i) := rfl

theorem continuous_actionL : Continuous (actionL (rank := rank)) := by
  apply continuous_clm_apply.mpr
  intro A
  change Continuous (fun R : MatrixFiber rank →L[ℝ] MatrixFiber rank => WithLp.toLp 2 (fun i => R (A i)))
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun i => continuous_id.clm_apply continuous_const))

variable {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [TopologicalSpace (TotalSpace (MatrixFiber rank) E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℝ (E x)] [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  (e f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas e] [MemTrivializationAtlas f]
  (w : NonlinearChartMeasure.Window) (b : Domain → B)
  (hb : ContinuousOn b w.chart.source) (hB : MapsTo b w.chart.source (e.baseSet ∩ f.baseSet))

def field (y : Domain) : CoefficientFiber rank →L[ℝ] CoefficientFiber rank :=
  actionL (e.coordChangeL ℝ f (b y))

include hb hB in
theorem field_continuousOn : ContinuousOn (field e f b) w.chart.source :=
  continuous_actionL.comp_continuousOn ((continuousOn_coordChange ℝ e f).comp hb hB)

def multiplyL : Lp (CoefficientFiber rank) 2 w.sourceMeasure →L[ℝ] Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  CompactChartOperator.multiplyL w (field e f b) (field_continuousOn e f w b hb hB) 2

theorem multiplyL_ae (A : Lp (CoefficientFiber rank) 2 w.sourceMeasure) :
    ∀ᵐ y ∂w.sourceMeasure, ∀ i : Fin 4, multiplyL e f w b hb hB A y i = e.coordChangeL ℝ f (b y) (A y i) := by
  filter_upwards [CompactChartOperator.multiply_ae w (field e f b) (field_continuousOn e f w b hb hB) 2 A] with y hy
  change multiplyL e f w b hb hB A y = _ at hy
  intro i
  rw [hy]
  rfl

theorem frame_coordinate {x : B} (hx : x ∈ e.baseSet ∩ f.baseSet) (v : E x) :
    e.coordChangeL ℝ f x (e.continuousLinearMapAt ℝ x v) = f.continuousLinearMapAt ℝ x v := by
  rw [Trivialization.coordChangeL_apply' e f hx, ← e.mk_symm hx.1]
  have he : e.symm x (e.continuousLinearMapAt ℝ x v) = v := by
    simpa only [e.symmL_apply hx.1] using e.symmL_continuousLinearMapAt (R := ℝ) hx.1 v
  rw [he, Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, ite_eq_left hx.2]

variable {μ : Measure Domain}

def transport (h : w.targetMeasure ≤ μ) : Lp (CoefficientFiber rank) 2 μ →L[ℝ] Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  (multiplyL e f w b hb hB).comp (NonlinearChartDifferential.pullL w h 2 (by norm_num))

theorem transport_ae (h : w.targetMeasure ≤ μ) (A : Lp (CoefficientFiber rank) 2 μ) :
    transport e f w b hb hB h A =ᵐ[w.sourceMeasure] fun y =>
      field e f b y (NonlinearChartDifferential.action (fderiv ℝ w.chart y) (A (NonlinearChartMeasure.point w.chart y))) := by
  filter_upwards [CompactChartOperator.multiply_ae w (field e f b) (field_continuousOn e f w b hb hB) 2
      (NonlinearChartDifferential.pullL w h 2 (by norm_num) A),
    NonlinearChartDifferential.pullL_ae w h 2 (by norm_num) A] with y hF hA
  change transport e f w b hb hB h A y = _ at hF
  rw [hF, hA]

end
end YangMillsUniqueness.Geometry.BundleFrameLpTransport
