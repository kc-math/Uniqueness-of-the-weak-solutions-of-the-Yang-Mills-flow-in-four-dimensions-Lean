import YangMillsUniqueness.Spatial.C2ChartCoefficients
import YangMillsUniqueness.Geometry.MetricChristoffelCurvature

/-!
# Actual L2 covariant derivatives for a local C1 positive metric

The inverse matrix and all Christoffel terms use the genuine metric.
Their local continuity and compact bounds construct the full lower-order
L2 term. Covariant and coordinate first derivatives control one another
with the actual value term retained. Local metric symmetry proves the
Christoffel cancellation in the exterior derivative.
-/

namespace YangMillsUniqueness.Geometry.ChartCovariantL2
noncomputable section
open MeasureTheory Spatial Set Filter WeakCoulombAlignment
open MetricChristoffelCurvature C2ChartCoefficients NonlinearChartMeasure HilbertCurvature
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : NormedAddCommGroup (Matrix (Fin 4) (Fin 4) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin 4 → Fin 4 → ℝ))
local instance : NormedSpace ℝ (Matrix (Fin 4) (Fin 4) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin 4 → Fin 4 → ℝ))
variable {rank : ℕ} (w : Window) (g : MetricField)
  (hg : ContDiffOn ℝ 1 g w.chart.source) (hpos : ∀ x ∈ w.chart.source, (g x).PosDef)

include hg hpos in
theorem inverse_continuousOn : ContinuousOn (fun x => (g x)⁻¹) w.chart.source := by
  intro x hx
  have hi : ContinuousAt (Inv.inv : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ) (g x) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hpos x hx).det_pos.ne'
  exact hi.comp_continuousWithinAt (hg.continuousOn x hx)

include hg in
theorem metricDerivative_continuousOn (i j k : Fin 4) :
    ContinuousOn (fun x => metricDerivative g x i j k) w.chart.source :=
  ((contDiffOn_pi.mp (contDiffOn_pi.mp hg j) k).continuousOn_fderiv_of_isOpen
    w.chart.open_source le_rfl).clm_apply
      (continuousOn_const (c := EuclideanSpace.basisFun (Fin 4) ℝ i))

include hg hpos in
theorem christoffel_continuousOn (k i j : Fin 4) :
    ContinuousOn (fun x => christoffel g x k i j) w.chart.source := by
  apply continuousOn_const.mul
  apply continuousOn_finsetSum Finset.univ
  intro l _
  exact (continuousOn_pi.mp (continuousOn_pi.mp (inverse_continuousOn w g hg hpos) k) l).mul
    (((metricDerivative_continuousOn w g hg i j l).add
      (metricDerivative_continuousOn w g hg j i l)).sub (metricDerivative_continuousOn w g hg l i j))

def operatorField (x : Domain) : CoefficientFiber rank →L[ℝ] TensorFiber rank :=
  C2ChartCoefficients.lowerL (fun i j k => christoffel g x k j i)

include hg hpos in
theorem operatorField_continuousOn : ContinuousOn (operatorField (rank := rank) g) w.chart.source :=
  continuous_lowerL.comp_continuousOn
    (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => continuousOn_pi.mpr fun k =>
      christoffel_continuousOn w g hg hpos k j i)

def christoffelL : Lp (CoefficientFiber rank) 2 w.sourceMeasure →L[ℝ] Lp (TensorFiber rank) 2 w.sourceMeasure :=
  CompactChartOperator.multiplyL w (operatorField g) (operatorField_continuousOn w g hg hpos) 2

theorem christoffelL_ae (A : Lp (CoefficientFiber rank) 2 w.sourceMeasure) :
    christoffelL w g hg hpos A =ᵐ[w.sourceMeasure] fun x =>
      WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => ∑ k : Fin 4, christoffel g x k j i • A x k)) :=
  CompactChartOperator.multiply_ae w (operatorField g) (operatorField_continuousOn w g hg hpos) 2 A

def covariant (A : Lp (CoefficientFiber rank) 2 w.sourceMeasure)
    (D : Lp (TensorFiber rank) 2 w.sourceMeasure) : Lp (TensorFiber rank) 2 w.sourceMeasure :=
  D - christoffelL w g hg hpos A

theorem norm_covariant_le (A : Lp (CoefficientFiber rank) 2 w.sourceMeasure)
    (D : Lp (TensorFiber rank) 2 w.sourceMeasure) :
    ‖covariant w g hg hpos A D‖ ≤ ‖D‖ + CompactChartOperator.bound w (operatorField (rank := rank) g) * ‖A‖ :=
  (norm_sub_le _ _).trans (add_le_add_right
    (CompactChartOperator.norm_multiply_le w (operatorField g) (operatorField_continuousOn w g hg hpos) 2 A) _)

theorem norm_coordinate_le (A : Lp (CoefficientFiber rank) 2 w.sourceMeasure)
    (D : Lp (TensorFiber rank) 2 w.sourceMeasure) :
    ‖D‖ ≤ ‖covariant w g hg hpos A D‖ + CompactChartOperator.bound w (operatorField (rank := rank) g) * ‖A‖ := by
  have he : D = covariant w g hg hpos A D + christoffelL w g hg hpos A := by simp only [covariant, sub_add_cancel]
  calc
    ‖D‖ = ‖covariant w g hg hpos A D + christoffelL w g hg hpos A‖ := congrArg norm he
    _ ≤ ‖covariant w g hg hpos A D‖ + ‖christoffelL w g hg hpos A‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_right
      (CompactChartOperator.norm_multiply_le w (operatorField g) (operatorField_continuousOn w g hg hpos) 2 A) _

include hpos in
theorem christoffel_symm_at {x : Domain} (hx : x ∈ w.chart.source) (k i j : Fin 4) :
    christoffel g x k i j = christoffel g x k j i := by
  have hD (l : Fin 4) : metricDerivative g x l i j = metricDerivative g x l j i := by
    have he : (fun y => g y i j) =ᶠ[𝓝 x] fun y => g y j i := by
      filter_upwards [w.chart.open_source.mem_nhds hx] with y hy
      simpa only [star_trivial] using ((hpos y hy).isHermitian.apply j i)
    exact congrArg (fun L : Domain →L[ℝ] ℝ => L (EuclideanSpace.basisFun (Fin 4) ℝ l)) he.fderiv_eq
  unfold christoffel
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [hD l]
  ring

theorem ae_exterior_cancellation (A : Lp (CoefficientFiber rank) 2 w.sourceMeasure)
    (D : Lp (TensorFiber rank) 2 w.sourceMeasure) : ∀ᵐ x ∂w.sourceMeasure, ∀ i j : Fin 4,
    covariant w g hg hpos A D x j i - covariant w g hg hpos A D x i j = D x j i - D x i j := by
  filter_upwards [Lp.coeFn_sub D (christoffelL w g hg hpos A), christoffelL_ae w g hg hpos A,
    ae_restrict_mem w.open_patch.measurableSet] with x hd hc hx
  intro i j
  change (D - christoffelL w g hg hpos A) x j i - (D - christoffelL w g hg hpos A) x i j = _
  rw [hd]
  change (D x - christoffelL w g hg hpos A x) j i - (D x - christoffelL w g hg hpos A x) i j = _
  rw [hc]
  simp only [PiLp.sub_apply, PiLp.toLp_apply, christoffel_symm_at w g hpos (w.patch_source hx) _ i j]
  abel

end
end YangMillsUniqueness.Geometry.ChartCovariantL2
