import YangMillsUniqueness.Geometry.NormalizedChartMetric
import YangMillsUniqueness.Geometry.TwoFormPrincipalPerturbation
import YangMillsUniqueness.Spatial.BoundedScalarLpOperator

/-! Actual small two-form metric coefficients in an actual normalized
Riemannian chart. A common positive ball is derived from smoothness and
the proved center metric. Measurable identity extensions construct genuine
global L2 principal-error multipliers with the requested small norm. -/

namespace YangMillsUniqueness.Geometry.NormalizedTwoFormFluxSmallness
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric TwoFormPrincipalPerturbation
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] (p : M)

def coefficient (i k j l : Fin 4) (x : Domain) : ℝ :=
  ChartMetricGram.density (NormalizedChartMetric.metric p) x*
    ((NormalizedChartMetric.metric p x)⁻¹ i j*(NormalizedChartMetric.metric p x)⁻¹ k l)

theorem coefficient_zero (i k j l : Fin 4) : coefficient p i k j l 0=identityCoefficient i k j l := by
  simp only [coefficient,ChartMetricGram.density,NormalizedChartMetric.metric_zero,Matrix.det_one,
    Real.sqrt_one,inv_one,one_mul,Matrix.one_apply,identityCoefficient]

structure SmallBall (δ : ℝ) where
  radius : ℝ
  positive : 0<radius
  nonneg : 0≤δ
  target : closedBall (0 : Domain) radius⊆(OrthonormalChartCoordinates.chart p).target
  small : ∀ x∈closedBall (0 : Domain) radius,∀ i k j l,
    ‖coefficient p i k j l x-identityCoefficient i k j l‖≤δ

variable {p} {δ : ℝ} (s : SmallBall p δ)

def errorValue (i k j l : Fin 4) (x : Domain) : ℝ := by
  classical
  exact if x∈ball (0 : Domain) s.radius then coefficient p i k j l x-identityCoefficient i k j l else 0

theorem errorValue_eq {x : Domain} (hx : x∈ball (0 : Domain) s.radius) (i k j l : Fin 4) :
    errorValue s i k j l x=coefficient p i k j l x-identityCoefficient i k j l := by
  simp only [errorValue,ite_eq_left hx]

theorem errorValue_bound (i k j l : Fin 4) (x : Domain) : ‖errorValue s i k j l x‖≤δ := by
  classical
  by_cases hx : x∈ball (0 : Domain) s.radius
  · rw [errorValue_eq s hx]
    exact s.small x (ball_subset_closedBall hx) i k j l
  · simp only [errorValue,ite_eq_right hx,norm_zero]
    exact s.nonneg

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

theorem coefficient_smooth (i k j l : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (coefficient p i k j l)
    (OrthonormalChartCoordinates.chart p).target :=
  (NormalizedChartMetric.density_smooth p).mul
    ((SmoothMetricFluxCoefficients.inverse_smooth (NormalizedChartMetric.metric p)
      (NormalizedChartMetric.metric_smooth_entry p) (fun _x hx => (NormalizedChartMetric.metric_posDef p hx).det_pos.ne') i j).mul
      (SmoothMetricFluxCoefficients.inverse_smooth (NormalizedChartMetric.metric p)
        (NormalizedChartMetric.metric_smooth_entry p) (fun _x hx => (NormalizedChartMetric.metric_posDef p hx).det_pos.ne') k l))

theorem nonempty_smallBall (p : M) {δ : ℝ} (hδ : 0<δ) : Nonempty (SmallBall p δ) := by
  have he (i k j l : Fin 4) : ∀ᶠ x in 𝓝 (0 : Domain),
      ‖coefficient p i k j l x-identityCoefficient i k j l‖<δ := by
    have hc := (coefficient_smooth (p := p) i k j l).continuousOn.continuousAt
      ((OrthonormalChartCoordinates.chart p).open_target.mem_nhds (OrthonormalChartCoordinates.target_zero p))
    have ht : Tendsto (fun x => ‖coefficient p i k j l x-identityCoefficient i k j l‖)
        (𝓝 (0 : Domain)) (𝓝 0) := by
      have hnorm : ContinuousAt (fun x : Domain => ‖coefficient p i k j l x-identityCoefficient i k j l‖) 0 :=
        (hc.sub continuousAt_const).norm
      simpa only [coefficient_zero,sub_self,norm_zero] using hnorm.tendsto
    exact ht.eventually (gt_mem_nhds hδ)
  have hall : ∀ᶠ x in 𝓝 (0 : Domain),∀ i k j l : Fin 4,
      ‖coefficient p i k j l x-identityCoefficient i k j l‖<δ :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun k =>
      Filter.eventually_all.mpr (fun j => Filter.eventually_all.mpr (fun l => he i k j l))))
  have htarget := (OrthonormalChartCoordinates.chart p).open_target.mem_nhds (OrthonormalChartCoordinates.target_zero p)
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp (hall.and htarget)
  refine ⟨⟨R/2,by positivity,hδ.le,?_,?_⟩⟩
  · intro x hx
    exact (hball ((closedBall_subset_ball (by linarith : R/2<R)) hx)).2
  · intro x hx i k j l
    exact ((hball ((closedBall_subset_ball (by linarith : R/2<R)) hx)).1 i k j l).le

theorem errorValue_measurable (i k j l : Fin 4) : Measurable (errorValue s i k j l) := by
  classical
  have hc : ContinuousOn (fun x => coefficient p i k j l x-identityCoefficient i k j l)
      (ball (0 : Domain) s.radius) :=
    ((coefficient_smooth (p := p) i k j l).continuousOn.sub continuousOn_const).mono
      (fun _x hx => s.target (ball_subset_closedBall hx))
  exact hc.measurable_piecewise continuous_zero.continuousOn measurableSet_ball

def errorScalar (i k j l : Fin 4) : BoundedScalarLpOperator.Data (volume : Measure Domain) where
  value := errorValue s i k j l
  measurable := (errorValue_measurable s i k j l).aestronglyMeasurable
  bound := δ
  nonneg := s.nonneg
  bounded := Eventually.of_forall (errorValue_bound s i k j l)

def errorOperator (rank : ℕ) (i k j l : Fin 4) :
    Lp (MatrixFiber rank) 2 (volume : Measure Domain) →L[ℝ] Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  BoundedScalarLpOperator.operator (errorScalar s i k j l) 2

theorem errorOperator_ae {rank : ℕ} (i k j l : Fin 4)
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain)) :
    errorOperator s rank i k j l q =ᵐ[volume] fun x => errorValue s i k j l x • q x :=
  BoundedScalarLpOperator.operator_ae (errorScalar s i k j l) 2 q

theorem norm_errorOperator_le (rank : ℕ) (i k j l : Fin 4) : ‖errorOperator s rank i k j l‖≤δ :=
  BoundedScalarLpOperator.norm_operator_le (errorScalar s i k j l) 2

end
end YangMillsUniqueness.Geometry.NormalizedTwoFormFluxSmallness
