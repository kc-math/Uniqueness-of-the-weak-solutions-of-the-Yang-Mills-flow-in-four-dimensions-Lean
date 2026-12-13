import YangMillsUniqueness.Geometry.PrincipalAtlasH1LocalTransport
import YangMillsUniqueness.Spatial.SmoothMatrixH1GraphDerivative

/-! Actual full derivative of the SAME original/canonical matrix-H1
transport. All chart and differentiated principal-frame factors remain. -/
namespace YangMillsUniqueness.Geometry.PrincipalAtlasH1GradientTransport
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter Metric
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

private theorem graph_gradient_congr {rank : ℕ} {b : Domain} {r : ℝ}
    (z w : SobolevTraceLinear.Space rank b r) (he : z=w) :
    ∀ᵐ x ∂domainMeasure (ball b r),∀ a : Fin 4,
      SobolevTraceLinear.graphGradient z x a=SobolevTraceLinear.graphGradient w x a :=
  Eventually.of_forall (fun x a=>congrArg (fun v : SobolevTraceLinear.Space rank b r=>
    SobolevTraceLinear.graphGradient v x a) he)

private def raw {rank : ℕ} (K dK q D : MatrixFiber rank) : MatrixFiber rank :=
  dK*q*MatrixFiber.transpose K+K*D*MatrixFiber.transpose K+K*q*MatrixFiber.transpose dK

private theorem raw_congr {rank : ℕ} {K L dK dL q p D E : MatrixFiber rank}
    (hK : K=L) (hd : dK=dL) (hq : q=p) (hD : D=E) : raw K dK q D=raw L dL p E := by
  rw [hK,hd,hq,hD]

variable {rank : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] (G : ClosedMatrixGroup rank)
  (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G) (pLeft pRight : M) (i j : ι)
  (y b : Domain) (r : ℝ)
  (d : PrincipalAtlasH1LocalTransport.Data G c pLeft pRight i j y b r) (hr : 0<r)
local notation "w" => PrincipalAtlasH1LocalTransport.window G c pLeft pRight i j y b r d
local notation "image_bound" => PrincipalAtlasH1LocalTransport.window_image G c pLeft pRight i j y b r d
local notation "K" => PrincipalAtlasH1LocalTransport.frameTransition G c pLeft i j
local notation "Q" => PrincipalAtlasH1LocalTransport.extension G c pLeft pRight i j y b r d
local notation "hQ" => PrincipalAtlasH1LocalTransport.extension_smooth G c pLeft pRight i j y b r d
local notation "H" => ManifoldSobolevChart.transition pLeft pRight

omit [IsManifold I (⊤ : ℕ∞) M] in
theorem extension_gradient_ae :
    BallPoincare.coordinateGradient Q=ᵐ[domainMeasure (ball y d.radius)] BallPoincare.coordinateGradient K := by
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
  exact SmoothBallGroupGauge.derivative_eq y d.radius
    (PrincipalAtlasH1LocalTransport.source_open G c pLeft pRight i j) d.within K hx

theorem pull_gradient_ae (z : SobolevTraceLinear.Space rank b r) :
    SobolevTraceLinear.graphGradient (PrincipalAtlasH1LocalTransport.pull G c pLeft pRight i j y b r d hr z)
      =ᵐ[domainMeasure (ball y d.radius)] fun x=>NonlinearChartDifferential.action (fderiv ℝ H x)
        (SobolevTraceLinear.graphGradient z (H x)) := by
  filter_upwards [NonlinearChartSobolev.gradientL_ae w image_bound (SobolevTraceLinear.graphGradient z),
    ae_restrict_mem isOpen_ball.measurableSet] with x hp hx
  change SobolevTraceLinear.graphGradient (PrincipalAtlasH1LocalTransport.pull G c pLeft pRight i j y b r d hr z) x=
    NonlinearChartDifferential.action (fderiv ℝ (w).chart x)
      (SobolevTraceLinear.graphGradient z (NonlinearChartMeasure.point (w).chart x)) at hp
  rw [NonlinearChartMeasure.point_eq _ ((w).patch_source hx)] at hp
  exact hp

/-- Full three-factor derivative, with the literal original chart Jacobian. -/
theorem operator_gradient_ae (z : SobolevTraceLinear.Space rank b r) :
    ∀ᵐ x ∂domainMeasure (ball y d.radius),∀ a : Fin 4,
      SobolevTraceLinear.graphGradient (PrincipalAtlasH1LocalTransport.operator G c pLeft pRight i j y b r d hr z) x a=
        BallPoincare.coordinateGradient K x a*SobolevTraceLinear.graphValue z (H x)*MatrixFiber.transpose (K x)+
        K x*(NonlinearChartDifferential.action (fderiv ℝ H x) (SobolevTraceLinear.graphGradient z (H x))) a*
          MatrixFiber.transpose (K x)+
        K x*SobolevTraceLinear.graphValue z (H x)*MatrixFiber.transpose (BallPoincare.coordinateGradient K x a) := by
  let zp := PrincipalAtlasH1LocalTransport.pull G c pLeft pRight i j y b r d hr z
  filter_upwards [graph_gradient_congr
      (PrincipalAtlasH1LocalTransport.operator G c pLeft pRight i j y b r d hr z)
      (SmoothMatrixH1GraphTransport.conjugate y d.positive Q hQ zp)
      (PrincipalAtlasH1LocalTransport.operator_apply G c pLeft pRight i j y b r d hr z),
    SmoothMatrixH1GraphDerivative.conjugate_gradient_ae y d.positive Q hQ zp,
    PrincipalAtlasH1LocalTransport.pull_value_ae G c pLeft pRight i j y b r d hr z,
    pull_gradient_ae G c pLeft pRight i j y b r d hr z,
    PrincipalAtlasH1LocalTransport.extension_ae G c pLeft pRight i j y b r d,
    extension_gradient_ae G c pLeft pRight i j y b r d] with x he hd hv hD hK hE
  intro a
  exact (he a).trans ((hd a).trans (raw_congr hK (congrArg (fun D : CoefficientFiber rank=>D a) hE)
    hv (congrArg (fun D : CoefficientFiber rank=>D a) hD)))

end
end YangMillsUniqueness.Geometry.PrincipalAtlasH1GradientTransport
