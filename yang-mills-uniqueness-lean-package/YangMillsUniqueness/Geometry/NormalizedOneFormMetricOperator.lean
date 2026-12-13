import YangMillsUniqueness.Geometry.NormalizedMetricLpPairingTransport
import YangMillsUniqueness.Spatial.LocalChartCompactTestLp

/-! The actual normalized density-cometric one-form operator is a
bounded L2 multiplier. Its same-field Piola law, proper-submodule
preservation and scalar test pairings are proved for genuine Lp classes. -/

namespace YangMillsUniqueness.Geometry.NormalizedOneFormMetricOperator
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology Matrix ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {rank : ℕ}

def field (q : M) (y : Domain) : CoefficientFiber rank →L[ℝ] CoefficientFiber rank :=
  ChartMetricGram.density (NormalizedChartMetric.metric q) y •
    MetricCoulombFlux.matrixAction (NormalizedChartMetric.metric q y)⁻¹

theorem field_act (q : M) (y : Domain) : field (rank := rank) q y=
    MetricDensityPullback.act (MetricDensityPullback.flux (NormalizedChartMetric.metric q y)) := by
  ext A i
  change ChartMetricGram.density (NormalizedChartMetric.metric q) y •
      (∑ j : Fin 4,(NormalizedChartMetric.metric q y)⁻¹ j i • A j)=_
  simp only [MetricDensityPullback.act_apply,MetricDensityPullback.flux_apply,Finset.smul_sum,smul_smul]
  rfl

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

theorem inverse_continuous (q : M) : ContinuousOn (fun y => (NormalizedChartMetric.metric q y)⁻¹)
    (OrthonormalChartCoordinates.chart q).target := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  exact (SmoothMetricFluxCoefficients.inverse_smooth (NormalizedChartMetric.metric q)
    (NormalizedChartMetric.metric_smooth_entry q) (fun _y hy => (NormalizedChartMetric.metric_posDef q hy).det_pos.ne') i j).continuousOn

theorem field_continuous_target (q : M) : ContinuousOn (field (rank := rank) q)
    (OrthonormalChartCoordinates.chart q).target :=
  (NormalizedChartMetric.density_smooth q).continuousOn.smul
    (MetricCoulombFlux.continuous_matrixAction.comp_continuousOn (inverse_continuous q))

variable {p q : M} {b : Domain} {r : ℝ} (d : NormalizedChartTransitionWindow.Data p q b r)
local notation "w" => NormalizedChartTransitionWindow.window d

theorem field_continuous : ContinuousOn (field (rank := rank) q) (w).chart.source :=
  (field_continuous_target q).mono (fun _y hy => hy.1)

def bound : ℝ := CompactChartOperator.bound (w).toWindow (field (rank := rank) q)

def operator : Lp (CoefficientFiber rank) 2 (w).sourceMeasure →L[ℝ] Lp (CoefficientFiber rank) 2 (w).sourceMeasure :=
  CompactChartOperator.multiplyL (w).toWindow (field q) (field_continuous d) 2

theorem operator_ae (A : Lp (CoefficientFiber rank) 2 (w).sourceMeasure) :
    operator d A =ᵐ[(w).sourceMeasure] fun y =>
      MetricDensityPullback.act (MetricDensityPullback.flux (NormalizedChartMetric.metric q y)) (A y) := by
  filter_upwards [CompactChartOperator.multiplyL_ae (w).toWindow (field q) (field_continuous d) 2 A] with y he
  change operator d A y=_ at he
  rw [he,field_act]

theorem norm_operator_le (A : Lp (CoefficientFiber rank) 2 (w).sourceMeasure) : ‖operator d A‖≤bound (rank := rank) d*‖A‖ :=
  CompactChartOperator.norm_multiplyL_le (w).toWindow (field q) (field_continuous d) 2 A

def weightedPull : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)) →L[ℝ]
    Lp (CoefficientFiber rank) 2 (w).sourceMeasure :=
  (operator d).comp (C2ChartOneForm.valueL w (NormalizedChartTransitionWindow.window_image d) 2 (by norm_num))

theorem weightedPull_ae (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) :
    weightedPull d Q =ᵐ[(w).sourceMeasure] fun y =>
      MetricDensityPullback.act (MetricDensityPullback.flux (NormalizedChartMetric.metric q y))
        (C2ChartOneForm.valueL w (NormalizedChartTransitionWindow.window_image d) 2 (by norm_num) Q y) :=
  operator_ae d _

theorem weightedPull_chart (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) :
    weightedPull d Q =ᵐ[(w).sourceMeasure] fun y =>
      |(NormalizedTransitionMetric.jacobianMatrix p q y).det| •
        MetricDensityPullback.act (NormalizedTransitionMetric.jacobianMatrix p q y)⁻¹
          (MetricDensityPullback.act (MetricDensityPullback.flux (metric p ((w).chart y))) (Q ((w).chart y))) := by
  filter_upwards [weightedPull_ae d Q,
    C2ChartOneForm.valueL_ae w (NormalizedChartTransitionWindow.window_image d) 2 (by norm_num) Q,
    ae_restrict_mem (w).open_patch.measurableSet] with y he hp hy
  rw [he,hp,NonlinearChartMeasure.point_eq _ ((w).patch_source hy),
    ←NormalizedMetricPointwisePairing.covector_action d y]
  exact NormalizedTransitionDensity.covector_flux d ((w).patch_compact hy) _

theorem operator_mem (L : Submodule ℝ (MatrixFiber rank))
    (A : Lp (CoefficientFiber rank) 2 (w).sourceMeasure) (hA : ∀ᵐ y ∂(w).sourceMeasure,∀ j,A y j∈L) :
    ∀ᵐ y ∂(w).sourceMeasure,∀ j,operator d A y j∈L := by
  filter_upwards [operator_ae d A,hA] with y he hl
  rw [he]
  intro i
  rw [MetricDensityPullback.act_apply]
  exact L.sum_mem (fun j _ => L.smul_mem _ (hl j))

theorem weightedPull_mem (L : Submodule ℝ (MatrixFiber rank))
    (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))
    (hQ : ∀ᵐ x ∂domainMeasure (ball b r),∀ j,Q x j∈L) :
    ∀ᵐ y ∂(w).sourceMeasure,∀ j,weightedPull d Q y j∈L := by
  apply operator_mem d L
  filter_upwards [C2ChartOneForm.valueL_ae w (NormalizedChartTransitionWindow.window_image d) 2 (by norm_num) Q,
    (NonlinearChartRestriction.quasiFrom (w).toWindow
      (NonlinearChartSobolev.image_measure_le (w).toWindow (NormalizedChartTransitionWindow.window_image d))).ae hQ] with y he hl
  intro i
  have hm : NonlinearChartDifferential.action (fderiv ℝ (w).chart y)
      (Q (NonlinearChartMeasure.point (w).chart y)) i∈L := by
    rw [NonlinearChartDifferential.action_apply]
    exact L.sum_mem (fun j _ => L.smul_mem _ (hl j))
  exact (congrArg (fun z : CoefficientFiber rank => z i) he).symm ▸ hm

theorem integral_pair_eq_inner (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))
    (B : Lp (CoefficientFiber rank) 2 (w).sourceMeasure) :
    (∫ y,NormalizedMetricPointwisePairing.one (NormalizedChartMetric.metric q y)
      (C2ChartOneForm.valueL w (NormalizedChartTransitionWindow.window_image d) 2 (by norm_num) Q y) (B y) ∂(w).sourceMeasure)=
      inner ℝ (weightedPull d Q) B := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weightedPull_ae d Q] with y he
  rw [he]
  rfl

theorem scalar_integrable (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))
    (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (v : CoefficientFiber rank) :
    Integrable (fun y => φ y*inner ℝ (weightedPull d Q y) v) (w).sourceMeasure := by
  apply (L2.integrable_inner (𝕜 := ℝ) (weightedPull d Q) (LocalChartCompactTestLp.targetValue w φ hφ hc v 2)).congr
  filter_upwards [LocalChartCompactTestLp.targetValue_ae w φ hφ hc v 2] with y he
  rw [he,real_inner_smul_right]

theorem scalar_pair (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))
    (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (v : CoefficientFiber rank) :
    inner ℝ (weightedPull d Q) (LocalChartCompactTestLp.targetValue w φ hφ hc v 2)=
      ∫ y,φ y*inner ℝ (weightedPull d Q y) v ∂(w).sourceMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [LocalChartCompactTestLp.targetValue_ae w φ hφ hc v 2] with y he
  rw [he,real_inner_smul_right]

end
end YangMillsUniqueness.Geometry.NormalizedOneFormMetricOperator
