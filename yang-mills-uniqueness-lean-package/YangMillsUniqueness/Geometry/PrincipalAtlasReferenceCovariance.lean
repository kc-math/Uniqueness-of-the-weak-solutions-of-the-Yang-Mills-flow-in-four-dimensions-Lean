import YangMillsUniqueness.Geometry.PrincipalAtlasH1GradientTransport
import YangMillsUniqueness.Geometry.OriginalPrincipalReferenceOneForm
import YangMillsUniqueness.Geometry.CocycleGaugeReferenceDerivative

/-! Reference covariance for the SAME actual original/canonical graph
transport. Both original reference laws and all derivative terms are
proved from the actual cocycle/chart data, not supplied as contracts. -/
namespace YangMillsUniqueness.Geometry.PrincipalAtlasReferenceCovariance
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

private theorem covariant_congr {rank : ℕ} {D E q p A : MatrixFiber rank}
    (hD : D=E) (hq : q=p) : D+A*q-q*A=E+A*p-p*A := by rw [hD,hq]

variable {rank : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

def reference (i : ι) (p : M) (x : Domain) : CoefficientFiber rank :=
  WithLp.toLp 2 (fun a=>OriginalPrincipalReference.potential G c i p x a)

variable (pLeft pRight : M) (i j : ι)
local notation "K" => PrincipalAtlasH1LocalTransport.frameTransition G c pLeft i j
local notation "H" => ManifoldSobolevChart.transition pLeft pRight
local notation "source" => PrincipalAtlasH1LocalTransport.source G c pLeft pRight i j

omit [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)] in
private theorem source_frames {x : Domain} (hx : x∈source) :
    x∈SmoothBundleFrame.source (OriginalPrincipalReference.frame G c i)
      (OriginalPrincipalReference.frame G c j) pLeft := by
  have ht := PrincipalAtlasH1LocalTransport.source_target G c pLeft pRight i j hx
  have hf := PrincipalAtlasH1LocalTransport.source_frames G c pLeft pRight i j hx
  exact ⟨(chartAt Domain pLeft).symm x,
    ⟨(chartAt Domain pLeft).map_target ht,hf.1,hf.2⟩,(chartAt Domain pLeft).right_inv ht⟩

/-- Full reference change, with literal chart Jacobian and the genuine dK. -/
theorem reference_change {x : Domain} (hx : x∈source) (a : Fin 4) :
    reference G c j pLeft x a=-(BallPoincare.coordinateGradient K x a*MatrixFiber.transpose (K x))+
      K x*(NonlinearChartDifferential.action (fderiv ℝ H x) (reference G c i pRight (H x))) a*
        MatrixFiber.transpose (K x) := by
  have hpure : PrincipalFrameCoordinates.potential (OriginalPrincipalReference.frameData G c) i j pLeft x a=
      -(BallPoincare.coordinateGradient K x a*MatrixFiber.transpose (K x)) := by
    rw [SmoothWeakGradient.coordinateGradient_apply]
    rfl
  have hchart : OriginalPrincipalReference.potential G c i pLeft x a=
      (NonlinearChartDifferential.action (fderiv ℝ H x) (reference G c i pRight (H x))) a := by
    rw [NonlinearChartDifferential.action_apply]
    exact OriginalPrincipalReferenceOneForm.chart_covariance G c i pLeft pRight
      (PrincipalAtlasH1LocalTransport.source_transition G c pLeft pRight i j hx)
      (PrincipalAtlasH1LocalTransport.source_frames G c pLeft pRight i j hx).1 a
  have he := OriginalPrincipalReference.affine G c i j pLeft (source_frames G c pLeft pRight i j hx) a
  rw [hpure,hchart] at he
  exact he

omit [T2Space M] [CompactSpace M] [RiemannianBundle (fun x : M=>TangentSpace I x)] in
/-- Inverse differentiation comes from actual proper-group orthogonality. -/
theorem inverse_direction {x : Domain} (hx : x∈source) (a : Fin 4) :
    MatrixFiber.transpose (BallPoincare.coordinateGradient K x a)=
      -(MatrixFiber.transpose (K x)*BallPoincare.coordinateGradient K x a*MatrixFiber.transpose (K x)) := by
  have hg : DifferentiableAt ℝ K x :=
    ((PrincipalAtlasH1LocalTransport.frameTransition_smooth G c pLeft pRight i j).contDiffAt
      ((PrincipalAtlasH1LocalTransport.source_open G c pLeft pRight i j).mem_nhds hx)).differentiableAt (by simp)
  have ho := MatrixRightLogarithm.orthogonality_derivative G hg
    (Eventually.of_forall (fun y=>G.mat_mem (c.transition i j ((chartAt Domain pLeft).symm y))))
    (EuclideanSpace.single a 1)
  have he := congrArg (fun X : MatrixFiber rank=>MatrixFiber.transpose (K x)*X) ho
  have hK : MatrixFiber.transpose (K x)*K x=1 := G.left_inverse (G.mat_mem _)
  simp only [mul_add,←mul_assoc,hK,one_mul,mul_zero] at he
  rw [SmoothWeakGradient.coordinateGradient_apply]
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [add_comm] using he

variable (y b : Domain) (r : ℝ)
  (d : PrincipalAtlasH1LocalTransport.Data G c pLeft pRight i j y b r) (hr : 0<r)

def covariant (q : Domain→MatrixFiber rank) (D : Domain→CoefficientFiber rank)
    (ref : Domain→CoefficientFiber rank) (x : Domain) : CoefficientFiber rank :=
  WithLp.toLp 2 (fun a=>D x a+ref x a*q x-q x*ref x a)

/-- The FULL original weak-reference derivative transports covariantly. -/
theorem operator_covariant_ae (z : SobolevTraceLinear.Space rank b r) :
    ∀ᵐ x ∂domainMeasure (ball y d.radius),∀ a : Fin 4,
      covariant (SobolevTraceLinear.graphValue (PrincipalAtlasH1LocalTransport.operator G c pLeft pRight i j y b r d hr z))
        (SobolevTraceLinear.graphGradient (PrincipalAtlasH1LocalTransport.operator G c pLeft pRight i j y b r d hr z))
        (reference G c j pLeft) x a=
      K x*(NonlinearChartDifferential.action (fderiv ℝ H x)
        (covariant (SobolevTraceLinear.graphValue z) (SobolevTraceLinear.graphGradient z)
          (reference G c i pRight) (H x))) a*MatrixFiber.transpose (K x) := by
  filter_upwards [PrincipalAtlasH1GradientTransport.operator_gradient_ae G c pLeft pRight i j y b r d hr z,
    PrincipalAtlasH1LocalTransport.operator_value_ae G c pLeft pRight i j y b r d hr z,
    ae_restrict_mem isOpen_ball.measurableSet] with x hD hq hx
  intro a
  have hsource := d.within (ball_subset_closedBall hx)
  have hA := reference_change G c pLeft pRight i j hsource a
  have hi := inverse_direction G c pLeft pRight i j hsource a
  have hK : MatrixFiber.transpose (K x)*K x=1 := G.left_inverse (G.mat_mem _)
  have he := CocycleGaugeReferenceDerivative.cancellation_algebra (K x) (MatrixFiber.transpose (K x))
    (BallPoincare.coordinateGradient K x a) (MatrixFiber.transpose (BallPoincare.coordinateGradient K x a))
    (SobolevTraceLinear.graphValue z (H x))
    ((NonlinearChartDifferential.action (fderiv ℝ H x) (SobolevTraceLinear.graphGradient z (H x))) a)
    (reference G c j pLeft x a)
    ((NonlinearChartDifferential.action (fderiv ℝ H x) (reference G c i pRight (H x))) a) hK hi hA
  have hact := congrArg (fun D : CoefficientFiber rank=>D a)
    (CocycleGaugeReferenceDerivative.action_covariant (fderiv ℝ H x)
      (SobolevTraceLinear.graphGradient z (H x)) (reference G c i pRight (H x))
      (SobolevTraceLinear.graphValue z (H x)))
  exact (covariant_congr (hD a) hq).trans (he.trans
    (congrArg (fun X : MatrixFiber rank=>K x*X*MatrixFiber.transpose (K x)) hact.symm))

end
end YangMillsUniqueness.Geometry.PrincipalAtlasReferenceCovariance
