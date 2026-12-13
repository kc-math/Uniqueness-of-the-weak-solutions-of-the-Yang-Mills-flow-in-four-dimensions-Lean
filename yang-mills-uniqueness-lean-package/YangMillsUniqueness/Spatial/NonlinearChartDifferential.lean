import YangMillsUniqueness.Spatial.NonlinearChartRestriction
import YangMillsUniqueness.Spatial.SmoothWeakGradient

/-!
# Actual bounded Jacobian action on spatial coefficient arrays

This is the cotangent action Dq -> Dq composed with Dchart, with the
actual Frechet derivative of the chart. Its operator field is continuous
on the chart source, measurably extended off it, and bounded by an actual
compact supremum. Restriction, coordinate composition and multiplication
construct a continuous linear map on actual Lp gradient classes.
-/

namespace YangMillsUniqueness.Spatial.NonlinearChartDifferential
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment NonlinearChartMeasure
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {rank : ℕ}

def action (L : Domain →L[ℝ] Domain) (D : CoefficientFiber rank) : CoefficientFiber rank :=
  WithLp.toLp 2 (fun i => ∑ a : Fin 4, (L (EuclideanSpace.single i 1)) a • D a)

@[simp] theorem action_apply (L : Domain →L[ℝ] Domain) (D : CoefficientFiber rank) (i : Fin 4) :
    action L D i = ∑ a : Fin 4, (L (EuclideanSpace.single i 1)) a • D a := rfl

private def actionLinear (L : Domain →L[ℝ] Domain) : CoefficientFiber rank →ₗ[ℝ] CoefficientFiber rank where
  toFun := action L
  map_add' D E := by ext i; simp only [action_apply, PiLp.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' s D := by
    ext i
    simp only [action_apply, PiLp.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun a _ => smul_comm _ _ _)

def actionL (L : Domain →L[ℝ] Domain) : CoefficientFiber rank →L[ℝ] CoefficientFiber rank :=
  (actionLinear L).toContinuousLinearMap

@[simp] theorem actionL_apply (L : Domain →L[ℝ] Domain) (D : CoefficientFiber rank) :
    actionL L D = action L D := rfl

private def operatorLinear : (Domain →L[ℝ] Domain) →ₗ[ℝ]
    (CoefficientFiber rank →L[ℝ] CoefficientFiber rank) where
  toFun := actionL
  map_add' L M := by
    ext D i
    simp only [actionL_apply, action_apply, add_apply, PiLp.add_apply,
      add_smul, Finset.sum_add_distrib]
  map_smul' s L := by
    ext D i
    simp only [actionL_apply, action_apply, smul_apply, PiLp.smul_apply,
      smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem continuous_actionL : Continuous (actionL (rank := rank)) :=
  operatorLinear.toContinuousLinearMap.continuous

theorem action_coordinateGradient (L : Domain →L[ℝ] Domain) (f : Domain → MatrixFiber rank)
    (y : Domain) (i : Fin 4) :
    action L (BallPoincare.coordinateGradient f y) i = fderiv ℝ f y (L (EuclideanSpace.single i 1)) := by
  rw [action_apply]
  simp only [SmoothWeakGradient.coordinateGradient_apply]
  have he := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (L (EuclideanSpace.single i 1))
  conv_rhs => rw [← he, map_sum]
  simp only [map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

variable (w : Window)

def bound (rank : ℕ) (w : Window) : ℝ :=
  max 0 (sSup ((fun x => ‖actionL (rank := rank) (fderiv ℝ w.chart x)‖) '' w.K))

theorem bound_nonneg : 0 ≤ bound rank w := le_max_left _ _

theorem norm_action_le_bound {x : Domain} (hx : x ∈ w.K) :
    ‖actionL (rank := rank) (fderiv ℝ w.chart x)‖ ≤ bound rank w := by
  have hc : ContinuousOn (fun y => ‖actionL (rank := rank) (fderiv ℝ w.chart y)‖) w.K :=
    ((continuous_actionL.comp_continuousOn
      (w.smooth.continuousOn_fderiv_of_isOpen w.chart.open_source (by norm_num))).norm).mono w.compact_source
  exact (le_csSup (w.compact.image_of_continuousOn hc).bddAbove (mem_image_of_mem _ hx)).trans (le_max_right _ _)

def field (rank : ℕ) (w : Window) (x : Domain) : CoefficientFiber rank →L[ℝ] CoefficientFiber rank := by
  classical
  exact if x ∈ w.chart.source then actionL (fderiv ℝ w.chart x) else 0

theorem field_eq {x : Domain} (hx : x ∈ w.chart.source) :
    field rank w x = actionL (fderiv ℝ w.chart x) := by simp only [field, ite_eq_left hx]

theorem field_measurable : Measurable (field rank w) := by
  classical
  exact (continuous_actionL.comp_continuousOn
    (w.smooth.continuousOn_fderiv_of_isOpen w.chart.open_source (by norm_num))).measurable_piecewise
      continuous_zero.continuousOn w.chart.open_source.measurableSet

theorem field_norm_le : ∀ᵐ x ∂w.sourceMeasure, ‖field rank w x‖ ≤ bound rank w := by
  filter_upwards [ae_restrict_mem w.open_patch.measurableSet] with x hx
  rw [field_eq w (w.patch_source hx)]
  exact norm_action_le_bound w (w.patch_compact hx)

theorem memLp_field {p : ℝ≥0∞} (D : Lp (CoefficientFiber rank) p w.sourceMeasure) :
    MemLp (fun x => field rank w x (D x)) p w.sourceMeasure := by
  have hm : AEStronglyMeasurable (fun x => field rank w x (D x)) w.sourceMeasure :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((field_measurable (rank := rank) w).aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable D))
  apply ((Lp.memLp D).norm.const_mul (bound rank w)).mono' hm
  filter_upwards [field_norm_le (rank := rank) w] with x hx
  exact ((field rank w x).le_opNorm (D x)).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

def multiply (p : ℝ≥0∞) [Fact (1 ≤ p)] (D : Lp (CoefficientFiber rank) p w.sourceMeasure) :
    Lp (CoefficientFiber rank) p w.sourceMeasure :=
  (memLp_field w D).toLp (fun x => field rank w x (D x))

theorem multiply_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (D : Lp (CoefficientFiber rank) p w.sourceMeasure) :
    multiply w p D =ᵐ[w.sourceMeasure] fun x => field rank w x (D x) := (memLp_field w D).coeFn_toLp

theorem norm_multiply_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (D : Lp (CoefficientFiber rank) p w.sourceMeasure) :
    ‖multiply w p D‖ ≤ bound rank w * ‖D‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiply_ae w p D, field_norm_le (rank := rank) w] with x he hx
  rw [he]
  exact ((field rank w x).le_opNorm (D x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private def multiplyLinear (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp (CoefficientFiber rank) p w.sourceMeasure →ₗ[ℝ] Lp (CoefficientFiber rank) p w.sourceMeasure where
  toFun := multiply w p
  map_add' D E := by
    apply Lp.ext
    filter_upwards [multiply_ae w p (D + E), multiply_ae w p D, multiply_ae w p E,
      Lp.coeFn_add D E, Lp.coeFn_add (multiply w p D) (multiply w p E)] with x hde hd he hin hout
    rw [hde, hout, hin]
    change field rank w x (D x + E x) = multiply w p D x + multiply w p E x
    rw [map_add, hd, he]
  map_smul' s D := by
    apply Lp.ext
    filter_upwards [multiply_ae w p (s • D), multiply_ae w p D,
      Lp.coeFn_smul s D, Lp.coeFn_smul s (multiply w p D)] with x hs hd hin hout
    change multiply w p (s • D) x = (s • multiply w p D) x
    rw [hs, hout, hin]
    change field rank w x (s • D x) = s • multiply w p D x
    rw [map_smul, hd]

def multiplyL (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp (CoefficientFiber rank) p w.sourceMeasure →L[ℝ] Lp (CoefficientFiber rank) p w.sourceMeasure :=
  (multiplyLinear w p).mkContinuous (bound rank w) (norm_multiply_le w p)

variable {μ : Measure Domain}

def pullL (h : w.targetMeasure ≤ μ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Lp (CoefficientFiber rank) p μ →L[ℝ] Lp (CoefficientFiber rank) p w.sourceMeasure :=
  (multiplyL w p).comp (NonlinearChartRestriction.pullFrom w h p hp)

theorem pullL_ae (h : w.targetMeasure ≤ μ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (D : Lp (CoefficientFiber rank) p μ) :
    pullL w h p hp D =ᵐ[w.sourceMeasure] fun x => action (fderiv ℝ w.chart x) (D (point w.chart x)) := by
  filter_upwards [multiply_ae w p (NonlinearChartRestriction.pullFrom w h p hp D),
    NonlinearChartRestriction.pullFrom_ae w h p hp D, ae_restrict_mem w.open_patch.measurableSet]
    with x hm hpull hx
  change multiply w p (NonlinearChartRestriction.pullFrom w h p hp D) x = _
  rw [hm, hpull, field_eq w (w.patch_source hx)]
  rfl

theorem norm_pullL_le (h : w.targetMeasure ≤ μ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (D : Lp (CoefficientFiber rank) p μ) :
    ‖pullL w h p hp D‖ ≤ (bound rank w * NonlinearChartLp.pullBound w p) * ‖D‖ := by
  exact (norm_multiply_le w p (NonlinearChartRestriction.pullFrom w h p hp D)).trans
    (by simpa only [mul_assoc] using
      (mul_le_mul_of_nonneg_left (NonlinearChartRestriction.norm_pullFrom_le w h p hp D)
        (bound_nonneg (rank := rank) w)))

end
end YangMillsUniqueness.Spatial.NonlinearChartDifferential
