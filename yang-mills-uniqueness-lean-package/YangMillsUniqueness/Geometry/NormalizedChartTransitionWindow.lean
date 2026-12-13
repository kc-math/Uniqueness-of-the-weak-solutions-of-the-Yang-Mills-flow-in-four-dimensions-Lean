import YangMillsUniqueness.Geometry.NormalizedChartSmoothness
import YangMillsUniqueness.Analysis.ConstructedCurvatureSmoothChart

/-! Actual smooth windows from normalized coordinates at any point q
to an original chart at p, with image inside the actual physical ball.
The two centers need not coincide. Smoothness and positive-radius windows
are derived from the actual manifold charts, and the SAME constructed
curvature inherits the proved H1/critical transport there. -/

namespace YangMillsUniqueness.Geometry.NormalizedChartTransitionWindow
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric C2ChartCoefficients
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]

def transition (p q : M) : OpenPartialHomeomorph Domain Domain :=
  (OrthonormalChartCoordinates.chart q).symm.trans (chartAt Domain p)

theorem transition_smooth (p q : M) : ContDiffOn ℝ (⊤ : ℕ∞) (transition p q) (transition p q).source := by
  have hf : ContMDiffOn I I (⊤ : ℕ∞) (chartAt Domain p) (chartAt Domain p).source := contMDiffOn_chart
  have hg : ContMDiffOn I I (⊤ : ℕ∞) (OrthonormalChartCoordinates.chart q).symm (transition p q).source :=
    (NormalizedChartSmoothness.inverse_smooth q).mono inter_subset_left
  have h := hf.comp hg (fun _x hx => hx.2)
  change ContMDiffOn I I (⊤ : ℕ∞) (transition p q) (transition p q).source at h
  exact h.contDiffOn

theorem inverse_smooth (p q : M) : ContDiffOn ℝ (⊤ : ℕ∞) (transition p q).symm (transition p q).target := by
  have hf := NormalizedChartSmoothness.chart_smooth q
  have hOld : ContMDiffOn I I (⊤ : ℕ∞) (chartAt Domain p).symm (chartAt Domain p).target := contMDiffOn_chart_symm
  have hg : ContMDiffOn I I (⊤ : ℕ∞) (chartAt Domain p).symm (transition p q).target :=
    hOld.mono inter_subset_left
  have h := hf.comp hg (fun _x hx => hx.2)
  change ContMDiffOn I I (⊤ : ℕ∞) (transition p q).symm (transition p q).target at h
  exact h.contDiffOn

theorem zero_source (p q : M) (hq : q∈(chartAt Domain p).source) : (0 : Domain)∈(transition p q).source := by
  refine ⟨OrthonormalChartCoordinates.target_zero q,?_⟩
  change (OrthonormalChartCoordinates.chart q).symm 0∈(chartAt Domain p).source
  rw [OrthonormalChartCoordinates.inverse_zero]
  exact hq

theorem zero_value (p q : M) : transition p q 0=chartAt Domain p q := by
  change chartAt Domain p ((OrthonormalChartCoordinates.chart q).symm 0)=_
  rw [OrthonormalChartCoordinates.inverse_zero]

structure Data (p q : M) (b : Domain) (r : ℝ) where
  radius : ℝ
  positive : 0<radius
  source : closedBall (0 : Domain) radius⊆(transition p q).source
  image : transition p q '' ball (0 : Domain) radius⊆ball b r

theorem nonempty_data (p q : M) {b : Domain} {r : ℝ} (hq : q∈(chartAt Domain p).source)
    (hb : chartAt Domain p q∈ball b r) : Nonempty (Data p q b r) := by
  have h0 := zero_source p q hq
  have hnb : (transition p q).source ∩ (transition p q) ⁻¹' ball b r∈𝓝 (0 : Domain) :=
    inter_mem ((transition p q).open_source.mem_nhds h0)
      (((transition p q).continuousAt h0).preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa only [zero_value] using hb)))
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp hnb
  have hsmall : closedBall (0 : Domain) (R/2)⊆ball (0 : Domain) R := closedBall_subset_ball (by linarith)
  refine ⟨⟨R/2,by positivity,?_,?_⟩⟩
  · intro x hx
    exact (hsub (hsmall hx)).1
  · rintro _ ⟨y,hy,rfl⟩
    exact (hsub (hsmall (ball_subset_closedBall hy))).2

theorem nonempty_data_at_ball_center (p : M) {b : Domain} {r : ℝ}
    (hb : b∈(chartAt Domain p).target) (hr : 0<r) : Nonempty (Data p ((chartAt Domain p).symm b) b r) := by
  apply nonempty_data p _ ((chartAt Domain p).map_target hb)
  rw [(chartAt Domain p).right_inv hb]
  exact mem_ball_self hr

def atBallCenter (p : M) {b : Domain} {r : ℝ} (hb : b∈(chartAt Domain p).target) (hr : 0<r) :
    Data p ((chartAt Domain p).symm b) b r := Classical.choice (nonempty_data_at_ball_center p hb hr)

theorem transition_ball_center (p : M) {b : Domain} (hb : b∈(chartAt Domain p).target) :
    transition p ((chartAt Domain p).symm b) 0=b := by
  rw [zero_value,(chartAt Domain p).right_inv hb]

variable {p q : M} {b : Domain} {r : ℝ} (d : Data p q b r)

def window : Window2 where
  chart := transition p q
  smooth := (transition_smooth p q).of_le (by simp)
  inverse_smooth := (inverse_smooth p q).of_le (by simp)
  K := closedBall (0 : Domain) d.radius
  compact := isCompact_closedBall _ _
  nonempty := ⟨0,mem_closedBall_self d.positive.le⟩
  compact_source := d.source
  U := ball (0 : Domain) d.radius
  open_patch := isOpen_ball
  patch_compact := ball_subset_closedBall
  smooth_two := (transition_smooth p q).of_le (by exact WithTop.coe_le_coe.mpr le_top)

theorem window_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (window d).chart (window d).chart.source := transition_smooth p q

theorem window_image : (window d).toWindow.image⊆ball b r := d.image

theorem atBallCenter_window_origin (p : M) {b : Domain} {r : ℝ}
    (hb : b∈(chartAt Domain p).target) (hr : 0<r) : (window (atBallCenter p hb hr)).chart 0=b :=
  transition_ball_center p hb

theorem normalized_target {y : Domain} (hy : y∈(window d).K) :
    y∈(OrthonormalChartCoordinates.chart q).target := (d.source hy).1

theorem inverse_mem_original {y : Domain} (hy : y∈(window d).K) :
    (OrthonormalChartCoordinates.chart q).symm y∈(chartAt Domain p).source := (d.source hy).2

theorem point_eq {y : Domain} (hy : y∈(window d).U) :
    NonlinearChartMeasure.point (window d).chart y=chartAt Domain p ((OrthonormalChartCoordinates.chart q).symm y) :=
  NonlinearChartMeasure.point_eq _ ((window d).patch_source hy)

variable {rank : ℕ} {T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t)) (hr : 0<r)

theorem curvature_weakGradient (t : ℝ) (i k : Fin 4) : WeakGradient (window d).U
    (ConstructedCurvatureSmoothChart.value O (window d) (window_smooth d) (window_image d) t i k)
    (ConstructedCurvatureSmoothChart.gradient O hpositive hr (window d) (window_smooth d) (window_image d) t i k) :=
  ConstructedCurvatureSmoothChart.weakGradient O hpositive hr (window d) (window_smooth d) (window_image d) t i k

theorem curvature_critical_compatible (t : ℝ) (i k : Fin 4) :
    ConstructedCurvatureSmoothChart.critical O hpositive hr (window d) (window_smooth d) (window_image d) t i k =ᵐ[(window d).sourceMeasure]
      ConstructedCurvatureSmoothChart.value O (window d) (window_smooth d) (window_image d) t i k :=
  ConstructedCurvatureSmoothChart.critical_compatible O hpositive hr (window d) (window_smooth d) (window_image d) t i k

include hr in
theorem curvature_of_same_connection {t : ℝ} (ht : t∈Ioc 0 T) :
    WeakExterior.WeakCurvature (window d).U
      (ConstructedGaugeChartSobolev.connectionTwo (window d).toWindow (window_image d) O (projIcc 0 T hT.le t))
      (SmoothChartTwoFormCompatibility.tensor (window d).U 2
        (ConstructedCurvatureSmoothChart.value O (window d) (window_smooth d) (window_image d) t)) :=
  ConstructedCurvatureSmoothChart.weakCurvature_at O hr (window d) (window_smooth d) (window_image d) ht

end
end YangMillsUniqueness.Geometry.NormalizedChartTransitionWindow
