import YangMillsUniqueness.Spatial.CompactPatchSmoothExtension
import YangMillsUniqueness.Gauge.BoundedFieldGroupGauge

/-! A locally smooth proper-group transition on a neighborhood of the
closed ball gives genuine bounded critical and Sobolev group gauges on
that ball. Only a matrix-valued extension is used outside; group
membership is required exactly on the actual working ball. -/
namespace YangMillsUniqueness.Gauge.SmoothBallGroupGauge
noncomputable section
open MeasureTheory Geometry Spatial Set Filter Metric
open WeakCoulombAlignment
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} (c : Domain) (r : ℝ) (G : ClosedMatrixGroup rank)
  {V : Set Domain} (hV : IsOpen V) (hclosed : closedBall c r⊆V)
  (K : Domain → MatrixFiber rank) (hK : ContDiffOn ℝ (⊤ : ℕ∞) K V)

omit G hK in
def extension (x : Domain) : MatrixFiber rank :=
  CompactPatchSmoothExtension.extend (isCompact_closedBall c r) hV hclosed (fun y _ => K y) x 0

omit G in
include hK in
theorem extension_smooth : ContDiff ℝ (⊤ : ℕ∞) (extension c r hV hclosed K) :=
  CompactPatchSmoothExtension.extend_smooth (isCompact_closedBall c r) hV hclosed (fun y _ => K y) (fun _ => hK) 0

omit G hK in
theorem extension_eq {x : Domain} (hx : x∈closedBall c r) : extension c r hV hclosed K x=K x :=
  CompactPatchSmoothExtension.extend_eq (isCompact_closedBall c r) hV hclosed (fun y _ => K y) hx 0

omit G hK in
theorem extension_eventually_eq {x : Domain} (hx : x∈ball c r) :
    extension c r hV hclosed K =ᶠ[𝓝 x] K := by
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact extension_eq c r hV hclosed K (ball_subset_closedBall hy)

omit G hK in
theorem derivative_eq {x : Domain} (hx : x∈ball c r) :
    BallPoincare.coordinateGradient (extension c r hV hclosed K) x=BallPoincare.coordinateGradient K x := by
  have he : fderiv ℝ (extension c r hV hclosed K) x=fderiv ℝ K x :=
    (extension_eventually_eq c r hV hclosed K hx).fderiv_eq
  apply PiLp.ext
  intro j
  exact congrArg (fun L => L (EuclideanSpace.basisFun (Fin 4) ℝ j)) he

omit G in
def field : BoundedCriticalH1Multiplier.Field rank c r :=
  BoundedCriticalFieldAlgebra.ofSmooth c (extension c r hV hclosed K) ((extension_smooth c r hV hclosed K hK).of_le (by simp))

omit G in
theorem field_value_ae : (field c r hV hclosed K hK).value =ᵐ[domainMeasure (ball c r)] K := by
  filter_upwards [BoundedCriticalFieldAlgebra.ofSmooth_value_ae c (extension c r hV hclosed K)
    ((extension_smooth c r hV hclosed K hK).of_le (by simp)),ae_restrict_mem isOpen_ball.measurableSet] with x hv hx
  exact hv.trans (extension_eq c r hV hclosed K (ball_subset_closedBall hx))

omit G in
theorem field_gradient_ae : (field c r hV hclosed K hK).gradient =ᵐ[domainMeasure (ball c r)] BallPoincare.coordinateGradient K := by
  filter_upwards [BoundedCriticalFieldAlgebra.ofSmooth_gradient_ae c (extension c r hV hclosed K)
    ((extension_smooth c r hV hclosed K hK).of_le (by simp)),ae_restrict_mem isOpen_ball.measurableSet] with x hd hx
  exact hd.trans (derivative_eq c r hV hclosed K hx)

variable (hG : ∀ x∈ball c r,K x∈G.carrier)

include hG in
theorem field_group : ∀ᵐ x ∂domainMeasure (ball c r),(field c r hV hclosed K hK).value x∈G.carrier := by
  filter_upwards [field_value_ae c r hV hclosed K hK,ae_restrict_mem isOpen_ball.measurableSet] with x hx hy
  rw [hx]
  exact hG x hy

def data : SobolevGroupGauge.Data G c r :=
  BoundedFieldGroupGauge.ofField c G (field c r hV hclosed K hK) (field_group c r G hV hclosed K hK hG)

theorem value_ae : (data c r G hV hclosed K hK hG).value.val =ᵐ[domainMeasure (ball c r)] K :=
  (BoundedCriticalFieldAlgebra.valueTwo_ae c (field c r hV hclosed K hK)).trans (field_value_ae c r hV hclosed K hK)

theorem gradient_ae : (data c r G hV hclosed K hK hG).derivative =ᵐ[domainMeasure (ball c r)] BallPoincare.coordinateGradient K :=
  (BoundedCriticalFieldAlgebra.gradientTwo_ae c (field c r hV hclosed K hK)).trans (field_gradient_ae c r hV hclosed K hK)

end
end YangMillsUniqueness.Gauge.SmoothBallGroupGauge
