import YangMillsUniqueness.Spatial.SmoothMatrixH1GraphTransport
import YangMillsUniqueness.Geometry.ManifoldSobolevChart
import YangMillsUniqueness.Geometry.PrincipalGaugeAutomorphism
import YangMillsUniqueness.Gauge.SmoothBallGroupGauge
import YangMillsUniqueness.Analysis.CauchyComparison
import YangMillsUniqueness.Spatial.LocalWeakGradientUniqueness

/-! Actual compact original/canonical chart and principal-frame transport
as a bounded LINEAR map on ambient matrix H1 differences. Geometry is
constructed from genuine open overlap and source-ball containment. -/
namespace YangMillsUniqueness.Geometry.PrincipalAtlasH1LocalTransport
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter Metric
open WeakCoulombAlignment ManifoldTangentMetric NonlinearChartMeasure
open scoped Bundle ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

private theorem conjugate_value_congr {rank : ℕ} (b : Domain) {r : ℝ} (hr : 0<r)
    (Q : Domain→MatrixFiber rank) (hQ : ContDiff ℝ (⊤ : ℕ∞) Q)
    (z : SobolevTraceLinear.Space rank b r) (f K : Domain→MatrixFiber rank)
    (hz : SobolevTraceLinear.graphValue z=ᵐ[domainMeasure (ball b r)] f)
    (hK : Q=ᵐ[domainMeasure (ball b r)] K) :
    SobolevTraceLinear.graphValue (SmoothMatrixH1GraphTransport.conjugate b hr Q hQ z)=ᵐ[
      domainMeasure (ball b r)] fun x=>K x*f x*MatrixFiber.transpose (K x) := by
  filter_upwards [SmoothMatrixH1GraphTransport.conjugate_value_ae b hr Q hQ z,hz,hK] with x hc hz' hk
  rw [hc,hz',hk]

private theorem graph_ext {rank : ℕ} {b : Domain} {r : ℝ}
    (z v : SobolevTraceLinear.Space rank b r)
    (hv : SobolevTraceLinear.graphValue z=SobolevTraceLinear.graphValue v) : z=v := by
  apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  apply Prod.ext
  · change SobolevTraceLinear.graphValue z=SobolevTraceLinear.graphValue v
    exact hv
  · change SobolevTraceLinear.graphGradient z=SobolevTraceLinear.graphGradient v
    apply LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball
      (SobolevTraceLinear.graphValue z) _ _ (SobolevTraceLinear.weak_gradient z)
    rw [hv]
    exact SobolevTraceLinear.weak_gradient v

variable {rank : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] (G : ClosedMatrixGroup rank)
  (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G) (pLeft pRight : M) (i j : ι)

def source : Set Domain := chartAt Domain pLeft ''
  ((c.baseSet i∩c.baseSet j)∩((chartAt Domain pLeft).source∩(chartAt Domain pRight).source))

omit [IsManifold I (⊤ : ℕ∞) M] in
theorem source_open : IsOpen (source G c pLeft pRight i j) :=
  (chartAt Domain pLeft).isOpen_image_of_subset_source
    (((c.open_baseSet i).inter (c.open_baseSet j)).inter
      ((chartAt Domain pLeft).open_source.inter (chartAt Domain pRight).open_source)) (fun _ hx=>hx.2.1)

omit [IsManifold I (⊤ : ℕ∞) M] in
theorem source_target : source G c pLeft pRight i j⊆(chartAt Domain pLeft).target := by
  rintro _ ⟨x,hx,rfl⟩
  exact (chartAt Domain pLeft).map_source hx.2.1

omit [IsManifold I (⊤ : ℕ∞) M] in
theorem source_frames : MapsTo (chartAt Domain pLeft).symm (source G c pLeft pRight i j)
    (c.baseSet i∩c.baseSet j) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [(chartAt Domain pLeft).left_inv hx.2.1]
  exact hx.1

omit [IsManifold I (⊤ : ℕ∞) M] in
theorem source_transition : source G c pLeft pRight i j⊆(ManifoldSobolevChart.transition pLeft pRight).source := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨(chartAt Domain pLeft).map_source hx.2.1,?_⟩
  change (chartAt Domain pLeft).symm (chartAt Domain pLeft x)∈(chartAt Domain pRight).source
  rw [(chartAt Domain pLeft).left_inv hx.2.1]
  exact hx.2.2

def frameTransition (x : Domain) : MatrixFiber rank := G.mat (c.transition i j ((chartAt Domain pLeft).symm x))

theorem frameTransition_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (frameTransition G c pLeft i j)
    (source G c pLeft pRight i j) := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact (c.smooth i j).comp ((contMDiffOn_chart_symm (x := pLeft)).mono
    (source_target G c pLeft pRight i j)) (source_frames G c pLeft pRight i j)

variable (y b : Domain) (r : ℝ)

structure Data where
  radius : ℝ
  positive : 0<radius
  within : closedBall y radius⊆source G c pLeft pRight i j
  image : ∀ x∈closedBall y radius,ManifoldSobolevChart.transition pLeft pRight x∈ball b r

omit [IsManifold I (⊤ : ℕ∞) M] in
theorem nonempty_data (hy : y∈source G c pLeft pRight i j)
    (hb : ManifoldSobolevChart.transition pLeft pRight y∈ball b r) :
    Nonempty (Data G c pLeft pRight i j y b r) := by
  have hn : source G c pLeft pRight i j∩
      (ManifoldSobolevChart.transition pLeft pRight) ⁻¹' ball b r∈𝓝 y :=
    inter_mem ((source_open G c pLeft pRight i j).mem_nhds hy)
      (((ManifoldSobolevChart.transition pLeft pRight).continuousAt
        (source_transition G c pLeft pRight i j hy)).preimage_mem_nhds (isOpen_ball.mem_nhds hb))
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp hn
  have hs : closedBall y (R/2)⊆ball y R := closedBall_subset_ball (half_lt_self hR)
  exact ⟨⟨R/2,half_pos hR,fun _ hx=>(hsub (hs hx)).1,fun _ hx=>(hsub (hs hx)).2⟩⟩

variable (d : Data G c pLeft pRight i j y b r)

def window : NonlinearChartMeasure.Window where
  chart := (ManifoldSobolevChart.transition pLeft pRight).restrOpen
    (source G c pLeft pRight i j) (source_open G c pLeft pRight i j)
  smooth := ((ManifoldSobolevChart.transition_smooth pLeft pRight).of_le (by simp)).mono inter_subset_left
  inverse_smooth := ((ManifoldSobolevChart.inverse_transition_smooth pLeft pRight).of_le (by simp)).mono inter_subset_left
  K := closedBall y d.radius
  compact := isCompact_closedBall _ _
  nonempty := ⟨y,mem_closedBall_self d.positive.le⟩
  compact_source := fun _ hx=>⟨source_transition G c pLeft pRight i j (d.within hx),d.within hx⟩
  U := ball y d.radius
  open_patch := isOpen_ball
  patch_compact := ball_subset_closedBall

theorem window_image : (window G c pLeft pRight i j y b r d).image⊆ball b r := by
  rintro _ ⟨x,hx,rfl⟩
  exact d.image x (ball_subset_closedBall hx)

def extension : Domain→MatrixFiber rank :=
  SmoothBallGroupGauge.extension y d.radius (source_open G c pLeft pRight i j) d.within
    (frameTransition G c pLeft i j)

theorem extension_smooth : ContDiff ℝ (⊤ : ℕ∞) (extension G c pLeft pRight i j y b r d) :=
  SmoothBallGroupGauge.extension_smooth y d.radius (source_open G c pLeft pRight i j) d.within
    (frameTransition G c pLeft i j) (frameTransition_smooth G c pLeft pRight i j)

omit [IsManifold I (⊤ : ℕ∞) M] in
theorem extension_ae : extension G c pLeft pRight i j y b r d=ᵐ[domainMeasure (ball y d.radius)]
    frameTransition G c pLeft i j := by
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
  exact SmoothBallGroupGauge.extension_eq y d.radius (source_open G c pLeft pRight i j)
    d.within (frameTransition G c pLeft i j) (ball_subset_closedBall hx)

variable (hr : 0<r)
local notation "w" => window G c pLeft pRight i j y b r d
local notation "image_bound" => window_image G c pLeft pRight i j y b r d

def pull : SobolevTraceLinear.Space rank b r→L[ℝ] SobolevTraceLinear.Space rank y d.radius :=
  (((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap).comp
    (((NonlinearChartSobolev.valueL w image_bound).comp SobolevTraceLinear.graphValue).prod
      ((NonlinearChartSobolev.gradientL w image_bound).comp SobolevTraceLinear.graphGradient))).codRestrict
    (WeakSobolevClosed.weakGraph (ball y d.radius)) (fun z=>(WeakSobolevClosed.mem_weakGraph_iff _ _).mpr
      (NonlinearChartSobolev.weakGradient_pull w image_bound hr
        (SobolevTraceLinear.graphValue z) (SobolevTraceLinear.graphGradient z) (SobolevTraceLinear.weak_gradient z)))

def operator : SobolevTraceLinear.Space rank b r→L[ℝ] SobolevTraceLinear.Space rank y d.radius :=
  (SmoothMatrixH1GraphTransport.conjugate y d.positive (extension G c pLeft pRight i j y b r d)
    (extension_smooth G c pLeft pRight i j y b r d)).comp (pull G c pLeft pRight i j y b r d hr)

def transported (z : SobolevTraceLinear.Space rank b r) : SobolevTraceLinear.Space rank y d.radius :=
  SmoothMatrixH1GraphTransport.conjugate y d.positive (extension G c pLeft pRight i j y b r d)
    (extension_smooth G c pLeft pRight i j y b r d) (pull G c pLeft pRight i j y b r d hr z)

theorem operator_apply (z : SobolevTraceLinear.Space rank b r) :
    operator G c pLeft pRight i j y b r d hr z=transported G c pLeft pRight i j y b r d hr z :=
  ContinuousLinearMap.comp_apply
    (SmoothMatrixH1GraphTransport.conjugate y d.positive (extension G c pLeft pRight i j y b r d)
      (extension_smooth G c pLeft pRight i j y b r d)) (pull G c pLeft pRight i j y b r d hr) z

theorem pull_value_ae (z : SobolevTraceLinear.Space rank b r) :
    SobolevTraceLinear.graphValue (pull G c pLeft pRight i j y b r d hr z)=ᵐ[domainMeasure (ball y d.radius)]
      fun x=>SobolevTraceLinear.graphValue z (ManifoldSobolevChart.transition pLeft pRight x) := by
  filter_upwards [NonlinearChartSobolev.valueL_ae w image_bound (SobolevTraceLinear.graphValue z),
    ae_restrict_mem isOpen_ball.measurableSet] with x hp hx
  change SobolevTraceLinear.graphValue (pull G c pLeft pRight i j y b r d hr z) x=_ at hp
  rw [hp,NonlinearChartMeasure.point_eq _ ((w).patch_source hx)]
  rfl

theorem transported_value_ae (z : SobolevTraceLinear.Space rank b r) :
    SobolevTraceLinear.graphValue (transported G c pLeft pRight i j y b r d hr z)=ᵐ[domainMeasure (ball y d.radius)]
      fun x=>frameTransition G c pLeft i j x*
        SobolevTraceLinear.graphValue z (ManifoldSobolevChart.transition pLeft pRight x)*
          MatrixFiber.transpose (frameTransition G c pLeft i j x) :=
  conjugate_value_congr y d.positive (extension G c pLeft pRight i j y b r d)
    (extension_smooth G c pLeft pRight i j y b r d) (pull G c pLeft pRight i j y b r d hr z)
    _ _ (pull_value_ae G c pLeft pRight i j y b r d hr z) (extension_ae G c pLeft pRight i j y b r d)

theorem operator_value_ae (z : SobolevTraceLinear.Space rank b r) :
    SobolevTraceLinear.graphValue (operator G c pLeft pRight i j y b r d hr z)=ᵐ[domainMeasure (ball y d.radius)]
      fun x=>frameTransition G c pLeft i j x*
        SobolevTraceLinear.graphValue z (ManifoldSobolevChart.transition pLeft pRight x)*
          MatrixFiber.transpose (frameTransition G c pLeft i j x) := by
  rw [operator_apply]
  exact transported_value_ae G c pLeft pRight i j y b r d hr z

theorem norm_operator_difference_le (z v : SobolevTraceLinear.Space rank b r) :
    ‖operator G c pLeft pRight i j y b r d hr z-operator G c pLeft pRight i j y b r d hr v‖≤
      ‖operator G c pLeft pRight i j y b r d hr‖*‖z-v‖ := by
  rw [←map_sub]
  exact (operator G c pLeft pRight i j y b r d hr).le_opNorm _

theorem operator_tendsto {z : ℕ→SobolevTraceLinear.Space rank b r} {v : SobolevTraceLinear.Space rank b r}
    (hz : Tendsto z atTop (𝓝 v)) : Tendsto (fun n=>operator G c pLeft pRight i j y b r d hr (z n)) atTop
      (𝓝 (operator G c pLeft pRight i j y b r d hr v)) :=
  ((operator G c pLeft pRight i j y b r d hr).continuous.tendsto v).comp hz

omit [IsManifold I (⊤ : ℕ∞) M] in
theorem coordinate_change (qF : M→G.Point) {x : M} (hx : x∈c.baseSet i∩c.baseSet j) :
    G.mat (PrincipalGaugeAutomorphism.coordinate G c qF j x)=
      G.mat (c.transition i j x)*G.mat (PrincipalGaugeAutomorphism.coordinate G c qF i x)*
        MatrixFiber.transpose (G.mat (c.transition i j x)) := by
  have he : PrincipalGaugeAutomorphism.coordinate G c qF j x=
      c.transition i j x*PrincipalGaugeAutomorphism.coordinate G c qF i x*(c.transition i j x)⁻¹ := by
    unfold PrincipalGaugeAutomorphism.coordinate
    rw [c.cocycle (c.indexAt x) i j x (c.mem_baseSet_at x) hx.1 hx.2,mul_inv_rev]
    simp only [mul_assoc]
  exact congrArg G.mat he

theorem operator_principal_value_ae (qF : M→G.Point) (z : SobolevTraceLinear.Space rank b r)
    (hsource : SobolevTraceLinear.graphValue z=ᵐ[domainMeasure (ball b r)]
      fun x=>G.mat (PrincipalGaugeAutomorphism.coordinate G c qF i ((chartAt Domain pRight).symm x))) :
    SobolevTraceLinear.graphValue (operator G c pLeft pRight i j y b r d hr z)=ᵐ[domainMeasure (ball y d.radius)]
      fun x=>G.mat (PrincipalGaugeAutomorphism.coordinate G c qF j ((chartAt Domain pLeft).symm x)) := by
  filter_upwards [operator_value_ae G c pLeft pRight i j y b r d hr z,
    (NonlinearChartRestriction.quasiFrom w (NonlinearChartSobolev.image_measure_le w image_bound)).ae hsource,
    ae_restrict_mem isOpen_ball.measurableSet] with x ho hs hx
  have hxS := d.within (ball_subset_closedBall hx)
  rw [NonlinearChartMeasure.point_eq _ ((w).patch_source hx)] at hs
  have hp : (chartAt Domain pRight).symm (ManifoldSobolevChart.transition pLeft pRight x)=
      (chartAt Domain pLeft).symm x := (chartAt Domain pRight).left_inv
        (source_transition G c pLeft pRight i j hxS).2
  change SobolevTraceLinear.graphValue z (ManifoldSobolevChart.transition pLeft pRight x)=
    G.mat (PrincipalGaugeAutomorphism.coordinate G c qF i
      ((chartAt Domain pRight).symm (ManifoldSobolevChart.transition pLeft pRight x))) at hs
  rw [hp] at hs
  rw [ho,hs]
  exact (coordinate_change G c i j qF (source_frames G c pLeft pRight i j hxS)).symm

theorem operator_group (z : SobolevTraceLinear.Space rank b r)
    (hz : ∀ᵐ x ∂domainMeasure (ball b r),SobolevTraceLinear.graphValue z x∈G.carrier) :
    ∀ᵐ x ∂domainMeasure (ball y d.radius),
      SobolevTraceLinear.graphValue (operator G c pLeft pRight i j y b r d hr z) x∈G.carrier := by
  filter_upwards [operator_value_ae G c pLeft pRight i j y b r d hr z,
    (NonlinearChartRestriction.quasiFrom w (NonlinearChartSobolev.image_measure_le w image_bound)).ae hz,
    ae_restrict_mem isOpen_ball.measurableSet] with x ho hg hx
  rw [NonlinearChartMeasure.point_eq _ ((w).patch_source hx)] at hg
  change SobolevTraceLinear.graphValue z (ManifoldSobolevChart.transition pLeft pRight x)∈G.carrier at hg
  rw [ho]
  exact G.mul_mem (G.mul_mem (G.mat_mem _) hg) (G.transpose_mem (G.mat_mem _))

/-- The target is identified with the SAME principal coefficient by
actual weak-gradient uniqueness, with no derivative-compatibility input. -/
theorem operator_eq_target (qF : M→G.Point) (z : SobolevTraceLinear.Space rank b r)
    (hsource : SobolevTraceLinear.graphValue z=ᵐ[domainMeasure (ball b r)]
      fun x=>G.mat (PrincipalGaugeAutomorphism.coordinate G c qF i ((chartAt Domain pRight).symm x)))
    (v : SobolevTraceLinear.Space rank y d.radius)
    (htarget : SobolevTraceLinear.graphValue v=ᵐ[domainMeasure (ball y d.radius)]
      fun x=>G.mat (PrincipalGaugeAutomorphism.coordinate G c qF j ((chartAt Domain pLeft).symm x))) :
    operator G c pLeft pRight i j y b r d hr z=v := by
  apply graph_ext
  exact Lp.ext ((operator_principal_value_ae G c pLeft pRight i j y b r d hr qF z hsource).trans htarget.symm)

end
end YangMillsUniqueness.Geometry.PrincipalAtlasH1LocalTransport
