import YangMillsUniqueness.Geometry.GeometricPhysicalConnectionOverlap
import YangMillsUniqueness.Geometry.GeometricTemporalCurvatureOverlap
import YangMillsUniqueness.Geometry.BundleOverlapBallRefinement
import YangMillsUniqueness.Spatial.RelativeGaugeSobolev
import YangMillsUniqueness.Spatial.BoundedCriticalGaugeField
import YangMillsUniqueness.Gauge.SmoothBallGroupGauge

/-! The actual raw spatial overlap gauge on a literal common ball.
The physical connection is used only in its original L2 class. -/
namespace YangMillsUniqueness.Geometry.GeometricSpatialOverlapGauge
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem affine_product_algebra {R : Type*} [Ring R]
    (K K' dK S dS AL AR aR : R) (hK : K'*K=1)
    (hA : AL=-(dK*K')+K*AR*K') (hS : dS=S*aR-AR*S) :
    dK*S+K*dS=(K*S)*aR-AL*(K*S) := by
  have hKS : K'*(K*S)=S := by rw [←mul_assoc,hK,one_mul]
  rw [hA,hS]
  simp only [add_mul,neg_mul,mul_assoc,hKS]
  noncomm_ring

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {i j : Index G c} (o : GeometricTemporalCurvatureOverlap.Overlap G c i j)
  (y : Domain) {bL bR : Domain} {rL rR : ℝ}
  (d : BundleOverlapBallRefinement.Data o y bL bR rL rR)

local notation "e" => BundleOverlapBallRefinement.window o y bL bR rL rR d
local notation "hL" => BundleOverlapBallRefinement.left_image o y bL bR rL rR d
local notation "hR" => BundleOverlapBallRefinement.right_image o y bL bR rL rR d
local notation "μ" => domainMeasure (ball y d.radius)

variable
  (hBL : ball bL rL⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
  (hBR : ball bR rR⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) j).U)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {PL : DiscreteRelativeGenerator.Node G bL rL} {PR : DiscreteRelativeGenerator.Node G bR rR}
  (U : GeometricBallTemporalCoulomb.Output G c i hBL u hT PL)
  (V : GeometricBallTemporalCoulomb.Output G c j hBR u hT PR)

def leftGauge (hrL : 0<rL) (t : Icc (0 : ℝ) T) : SobolevGroupGauge.Data G y d.radius :=
  let Q := ChartSobolevGauge.pull (e).leftWindow hL hrL (ConstructedGaugeChartSobolev.sourceGauge U t)
  ⟨Q.value,Q.derivative,Q.weak_gradient⟩

def rightGauge (hrR : 0<rR) (t : Icc (0 : ℝ) T) : SobolevGroupGauge.Data G y d.radius :=
  let Q := ChartSobolevGauge.pull (e).rightWindow hR hrR (ConstructedGaugeChartSobolev.sourceGauge V t)
  ⟨Q.value,Q.derivative,Q.weak_gradient⟩

def leftPhysical (t : Icc (0 : ℝ) T) : Lp (CoefficientFiber rank) 2 μ :=
  ConstructedGaugeChartSobolev.physical (e).leftWindow hL U t
def rightPhysical (t : Icc (0 : ℝ) T) : Lp (CoefficientFiber rank) 2 μ :=
  ConstructedGaugeChartSobolev.physical (e).rightWindow hR V t
def leftConnection (t : Icc (0 : ℝ) T) : Lp (CoefficientFiber rank) 2 μ :=
  ConstructedGaugeChartSobolev.connectionTwo (e).leftWindow hL U t
def rightConnection (t : Icc (0 : ℝ) T) : Lp (CoefficientFiber rank) 2 μ :=
  ConstructedGaugeChartSobolev.connectionTwo (e).rightWindow hR V t
def leftConnectionFour (t : Icc (0 : ℝ) T) : Lp (CoefficientFiber rank) 4 μ :=
  ConstructedGaugeChartSobolev.connectionFour (e).leftWindow hL U t
def rightConnectionFour (t : Icc (0 : ℝ) T) : Lp (CoefficientFiber rank) 4 μ :=
  ConstructedGaugeChartSobolev.connectionFour (e).rightWindow hR V t

theorem left_value_ae (hrL : 0<rL) (t : Icc (0 : ℝ) T) :
    (leftGauge G c o y d hBL u U hrL t).value.val =ᵐ[μ]
      ConstructedGaugeChart.gauge (e).leftWindow U t :=
  ConstructedGaugeChart.path_ae (e).leftWindow hL U t

theorem right_value_ae (hrR : 0<rR) (t : Icc (0 : ℝ) T) :
    (rightGauge G c o y d hBR u V hrR t).value.val =ᵐ[μ]
      ConstructedGaugeChart.gauge (e).rightWindow V t :=
  ConstructedGaugeChart.path_ae (e).rightWindow hR V t

theorem left_equation (hrL : 0<rL) (t : Icc (0 : ℝ) T) : ∀ᵐ x ∂μ,∀ a : Fin 4,
    (leftGauge G c o y d hBL u U hrL t).derivative x a=
      (leftGauge G c o y d hBL u U hrL t).value.val x*leftConnection G c o y d hBL u U t x a-
        leftPhysical G c o y d hBL u U t x a*(leftGauge G c o y d hBL u U hrL t).value.val x := by
  filter_upwards [ConstructedGaugeChartSobolev.firstOrder_equation (e).leftWindow hL U t,
    left_value_ae G c o y d hBL u U hrL t] with x he hv
  intro a
  exact (congrArg (fun X : CoefficientFiber rank => X a) he).trans (by rw [hv]; rfl)

theorem right_equation (hrR : 0<rR) (t : Icc (0 : ℝ) T) : ∀ᵐ x ∂μ,∀ a : Fin 4,
    (rightGauge G c o y d hBR u V hrR t).derivative x a=
      (rightGauge G c o y d hBR u V hrR t).value.val x*rightConnection G c o y d hBR u V t x a-
        rightPhysical G c o y d hBR u V t x a*(rightGauge G c o y d hBR u V hrR t).value.val x := by
  filter_upwards [ConstructedGaugeChartSobolev.firstOrder_equation (e).rightWindow hR V t,
    right_value_ae G c o y d hBR u V hrR t] with x he hv
  intro a
  exact (congrArg (fun X : CoefficientFiber rank => X a) he).trans (by rw [hv]; rfl)

theorem left_physical_eq (t : Icc (0 : ℝ) T) :
    leftPhysical G c o y d hBL u U t=GeometricPhysicalConnectionOverlap.left G c e (u.connection t) := by
  exact (congrArg (ChartSobolevGauge.oneFormL (e).leftWindow hL) (U.physical t)).trans
    (GeometricPhysicalConnectionOverlap.left_ball_eq G c e hBL hL (u.connection t))

theorem right_physical_eq (t : Icc (0 : ℝ) T) :
    rightPhysical G c o y d hBR u V t=GeometricPhysicalConnectionOverlap.right G c e (u.connection t) := by
  exact (congrArg (ChartSobolevGauge.oneFormL (e).rightWindow hR) (V.physical t)).trans
    (GeometricPhysicalConnectionOverlap.right_ball_eq G c e hBR hR (u.connection t))

theorem physical_affine_ae (t : Icc (0 : ℝ) T) : ∀ᵐ x ∂μ,∀ a : Fin 4,
    leftPhysical G c o y d hBL u U t x a=
      -(fderiv ℝ (GeometricPhysicalConnectionOverlap.transition G c o) x (EuclideanSpace.single a 1)*
        MatrixFiber.transpose (GeometricPhysicalConnectionOverlap.transition G c o x))+
      GeometricPhysicalConnectionOverlap.transition G c o x*rightPhysical G c o y d hBR u V t x a*
        MatrixFiber.transpose (GeometricPhysicalConnectionOverlap.transition G c o x) := by
  filter_upwards [GeometricPhysicalConnectionOverlap.affine_ae G c e (u.connection t)] with x hx
  intro a
  have hl := congrArg (fun X : Lp (CoefficientFiber rank) 2 μ => X x a)
    (left_physical_eq G c o y d hBL u U t)
  have hr := congrArg (fun X : Lp (CoefficientFiber rank) 2 μ => X x a)
    (right_physical_eq G c o y d hBR u V t)
  exact hl.trans ((hx a).trans (congrArg (fun Z : MatrixFiber rank =>
    -(fderiv ℝ (GeometricPhysicalConnectionOverlap.transition G c o) x (EuclideanSpace.single a 1)*
      MatrixFiber.transpose (GeometricPhysicalConnectionOverlap.transition G c o x))+
      GeometricPhysicalConnectionOverlap.transition G c o x*Z*
        MatrixFiber.transpose (GeometricPhysicalConnectionOverlap.transition G c o x)) hr.symm))


def principalGauge : SobolevGroupGauge.Data G y d.radius :=
  SmoothBallGroupGauge.data y d.radius G o.open_patch d.within
    (GeometricPhysicalConnectionOverlap.transition G c o)
    (GeometricPhysicalConnectionOverlap.transition_smooth G c o)
    (fun _ hx => GeometricPhysicalConnectionOverlap.transition_group G c o
      (d.within (ball_subset_closedBall hx)))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem principal_value_ae : (principalGauge G c o y d).value.val =ᵐ[μ]
    GeometricPhysicalConnectionOverlap.transition G c o :=
  SmoothBallGroupGauge.value_ae y d.radius G o.open_patch d.within
    (GeometricPhysicalConnectionOverlap.transition G c o)
    (GeometricPhysicalConnectionOverlap.transition_smooth G c o)
    (fun _ hx => GeometricPhysicalConnectionOverlap.transition_group G c o
      (d.within (ball_subset_closedBall hx)))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem principal_derivative_ae : ∀ᵐ x ∂μ,∀ a : Fin 4,
    (principalGauge G c o y d).derivative x a=
      fderiv ℝ (GeometricPhysicalConnectionOverlap.transition G c o) x (EuclideanSpace.single a 1) := by
  filter_upwards [SmoothBallGroupGauge.gradient_ae y d.radius G o.open_patch d.within
    (GeometricPhysicalConnectionOverlap.transition G c o)
    (GeometricPhysicalConnectionOverlap.transition_smooth G c o)
    (fun _ hx => GeometricPhysicalConnectionOverlap.transition_group G c o
      (d.within (ball_subset_closedBall hx)))] with x hx
  intro a
  exact (congrArg (fun Z : CoefficientFiber rank => Z a) hx).trans
    (SmoothWeakGradient.coordinateGradient_apply _ x a)

def transportedRight (hrR : 0<rR) (t : Icc (0 : ℝ) T) : SobolevGroupGauge.Data G y d.radius :=
  SobolevGroupGauge.Data.compose d.positive (principalGauge G c o y d)
    (rightGauge G c o y d hBR u V hrR t)

theorem transported_equation (hrR : 0<rR) (t : Icc (0 : ℝ) T) : ∀ᵐ x ∂μ,∀ a : Fin 4,
    (transportedRight G c o y d hBR u V hrR t).derivative x a=
      (transportedRight G c o y d hBR u V hrR t).value.val x*rightConnection G c o y d hBR u V t x a-
        leftPhysical G c o y d hBL u U t x a*(transportedRight G c o y d hBR u V hrR t).value.val x := by
  filter_upwards [SobolevGroupGauge.Data.compose_derivative_ae d.positive
      (principalGauge G c o y d) (rightGauge G c o y d hBR u V hrR t),
    SobolevGroupGauge.Data.compose_value_ae d.positive
      (principalGauge G c o y d) (rightGauge G c o y d hBR u V hrR t),
    principal_value_ae G c o y d,principal_derivative_ae G c o y d,
    (principalGauge G c o y d).value.property,
    right_equation G c o y d hBR u V hrR t,
    physical_affine_ae G c o y d hBL hBR u U V t] with x hd hv hk hdk hgroup hS hA
  intro a
  change (transportedRight G c o y d hBR u V hrR t).value.val x=_ at hv
  change ∀ a : Fin 4,(transportedRight G c o y d hBR u V hrR t).derivative x a=_ at hd
  rw [hv,hd a]
  have he := affine_product_algebra
    ((principalGauge G c o y d).value.val x)
    (MatrixFiber.transpose ((principalGauge G c o y d).value.val x))
    ((principalGauge G c o y d).derivative x a)
    ((rightGauge G c o y d hBR u V hrR t).value.val x)
    ((rightGauge G c o y d hBR u V hrR t).derivative x a)
    (leftPhysical G c o y d hBL u U t x a)
    (rightPhysical G c o y d hBR u V t x a)
    (rightConnection G c o y d hBR u V t x a) (G.left_inverse hgroup)
    (by rw [hk,hdk a]; exact hA a) (hS a)
  exact he

def value (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) : Lp (MatrixFiber rank) 2 μ :=
  RelativeGaugeSobolev.relative G (leftGauge G c o y d hBL u U hrL t).value
    (transportedRight G c o y d hBR u V hrR t).value

def gradient (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) : Lp (CoefficientFiber rank) 2 μ :=
  RelativeGaugeSobolev.gradient G (leftGauge G c o y d hBL u U hrL t).value
    (transportedRight G c o y d hBR u V hrR t).value
    (leftGauge G c o y d hBL u U hrL t).derivative
    (transportedRight G c o y d hBR u V hrR t).derivative

theorem weak_gradient (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) :
    WeakGradient (ball y d.radius) (value G c o y d hBL hBR u U V hrL hrR t)
      (gradient G c o y d hBL hBR u U V hrL hrR t) :=
  RelativeGaugeSobolev.weakGradient G (leftGauge G c o y d hBL u U hrL t).value
    (transportedRight G c o y d hBR u V hrR t).value d.positive
    (leftGauge G c o y d hBL u U hrL t).derivative
    (transportedRight G c o y d hBR u V hrR t).derivative
    (leftGauge G c o y d hBL u U hrL t).weak_gradient
    (transportedRight G c o y d hBR u V hrR t).weak_gradient

theorem value_mem (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) :
    ∀ᵐ x ∂μ,value G c o y d hBL hBR u U V hrL hrR t x∈G.carrier :=
  RelativeGaugeSobolev.relative_mem G (leftGauge G c o y d hBL u U hrL t).value
    (transportedRight G c o y d hBR u V hrR t).value

theorem value_orthogonal (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) :
    ∀ᵐ x ∂μ,value G c o y d hBL hBR u U V hrL hrR t x*
      MatrixFiber.transpose (value G c o y d hBL hBR u U V hrL hrR t x)=1 :=
  (value_mem G c o y d hBL hBR u U V hrL hrR t).mono fun _ hx => G.orthogonal _ hx

theorem equation (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) : ∀ᵐ x ∂μ,∀ a : Fin 4,
    gradient G c o y d hBL hBR u U V hrL hrR t x a=
      value G c o y d hBL hBR u U V hrL hrR t x*rightConnection G c o y d hBR u V t x a-
        leftConnection G c o y d hBL u U t x a*value G c o y d hBL hBR u U V hrL hrR t x := by
  filter_upwards [RelativeGaugeSobolev.forced_equation G
    (leftGauge G c o y d hBL u U hrL t).value
    (transportedRight G c o y d hBR u V hrR t).value d.positive
    (leftGauge G c o y d hBL u U hrL t).derivative
    (transportedRight G c o y d hBR u V hrR t).derivative
    (leftPhysical G c o y d hBL u U t) (leftPhysical G c o y d hBL u U t)
    (leftConnection G c o y d hBL u U t) (rightConnection G c o y d hBR u V t)
    (leftGauge G c o y d hBL u U hrL t).weak_gradient
    (left_equation G c o y d hBL u U hrL t)
    (transported_equation G c o y d hBL hBR u U V hrR t)] with x hx
  intro a
  simpa only [gradient,value,sub_self,mul_zero,zero_mul,add_zero] using hx a

theorem value_ae (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) :
    value G c o y d hBL hBR u U V hrL hrR t =ᵐ[μ]
      GeometricTemporalCurvatureOverlap.overlap G c e hBL hBR u U V t := by
  filter_upwards [RelativeGaugeSobolev.relative_ae G
    (leftGauge G c o y d hBL u U hrL t).value
    (transportedRight G c o y d hBR u V hrR t).value,
    SobolevGroupGauge.Data.compose_value_ae d.positive
      (principalGauge G c o y d) (rightGauge G c o y d hBR u V hrR t),
    principal_value_ae G c o y d,left_value_ae G c o y d hBL u U hrL t,
    right_value_ae G c o y d hBR u V hrR t] with x hv hp hk hl hr
  change value G c o y d hBL hBR u U V hrL hrR t x=_ at hv
  change (transportedRight G c o y d hBR u V hrR t).value.val x=_ at hp
  rw [hv,hp,hk,hl,hr]
  exact (mul_assoc _ _ _).symm

theorem equation_four (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) : ∀ᵐ x ∂μ,∀ a : Fin 4,
    gradient G c o y d hBL hBR u U V hrL hrR t x a=
      value G c o y d hBL hBR u U V hrL hrR t x*rightConnectionFour G c o y d hBR u V t x a-
        leftConnectionFour G c o y d hBL u U t x a*value G c o y d hBL hBR u U V hrL hrR t x := by
  filter_upwards [equation G c o y d hBL hBR u U V hrL hrR t,
    ConstructedGaugeChartSobolev.connectionFour_compatible (e).leftWindow hL U t,
    ConstructedGaugeChartSobolev.connectionFour_compatible (e).rightWindow hR V t] with x hx hl hr
  intro a
  rw [show leftConnectionFour G c o y d hBL u U t x=leftConnection G c o y d hBL u U t x from hl,
    show rightConnectionFour G c o y d hBR u V t x=rightConnection G c o y d hBR u V t x from hr]
  exact hx a

def criticalField (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) :
    BoundedCriticalH1Multiplier.Field rank y d.radius :=
  BoundedCriticalGaugeField.ofEquation (value G c o y d hBL hBR u U V hrL hrR t)
    (value_orthogonal G c o y d hBL hBR u U V hrL hrR t)
    (gradient G c o y d hBL hBR u U V hrL hrR t)
    (weak_gradient G c o y d hBL hBR u U V hrL hrR t)
    (leftConnectionFour G c o y d hBL u U t) (rightConnectionFour G c o y d hBR u V t)
    (equation_four G c o y d hBL hBR u U V hrL hrR t)

theorem critical_value_ae (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) :
    (criticalField G c o y d hBL hBR u U V hrL hrR t).value =ᵐ[μ]
      GeometricTemporalCurvatureOverlap.overlap G c e hBL hBR u U V t :=
  (BoundedCriticalGaugeField.boundedValue_ae
    (value G c o y d hBL hBR u U V hrL hrR t)
    (value_orthogonal G c o y d hBL hBR u U V hrL hrR t)).trans
    (value_ae G c o y d hBL hBR u U V hrL hrR t)

theorem critical_gradient_ae (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) :
    (criticalField G c o y d hBL hBR u U V hrL hrR t).gradient =ᵐ[μ]
      gradient G c o y d hBL hBR u U V hrL hrR t :=
  BoundedCriticalGaugeField.derivative_four_ae (value G c o y d hBL hBR u U V hrL hrR t)
    (value_orthogonal G c o y d hBL hBR u U V hrL hrR t)
    (gradient G c o y d hBL hBR u U V hrL hrR t)
    (leftConnectionFour G c o y d hBL u U t) (rightConnectionFour G c o y d hBR u V t)
    (equation_four G c o y d hBL hBR u U V hrL hrR t)

theorem norm_critical_gradient_le (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) :
    ‖(criticalField G c o y d hBL hBR u U V hrL hrR t).gradient‖≤
      ‖rightConnectionFour G c o y d hBR u V t‖+‖leftConnectionFour G c o y d hBL u U t‖ :=
  BoundedCriticalGaugeField.norm_derivative_le (value G c o y d hBL hBR u U V hrL hrR t)
    (value_orthogonal G c o y d hBL hBR u U V hrL hrR t)
    (gradient G c o y d hBL hBR u U V hrL hrR t)
    (weak_gradient G c o y d hBL hBR u U V hrL hrR t)
    (leftConnectionFour G c o y d hBL u U t) (rightConnectionFour G c o y d hBR u V t)
    (equation_four G c o y d hBL hBR u U V hrL hrR t)


theorem critical_group (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) :
    ∀ᵐ x ∂μ,(criticalField G c o y d hBL hBR u U V hrL hrR t).value x∈G.carrier := by
  filter_upwards [BoundedCriticalGaugeField.boundedValue_ae
    (value G c o y d hBL hBR u U V hrL hrR t)
    (value_orthogonal G c o y d hBL hBR u U V hrL hrR t),
    value_mem G c o y d hBL hBR u U V hrL hrR t] with x hx hg
  change (criticalField G c o y d hBL hBR u U V hrL hrR t).value x=_ at hx
  rw [hx]
  exact hg

theorem critical_orthogonal (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) :
    ∀ᵐ x ∂μ,(criticalField G c o y d hBL hBR u U V hrL hrR t).value x*
      MatrixFiber.transpose ((criticalField G c o y d hBL hBR u U V hrL hrR t).value x)=1 :=
  (critical_group G c o y d hBL hBR u U V hrL hrR t).mono fun _ hx => G.orthogonal _ hx

theorem critical_equation (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) : ∀ᵐ x ∂μ,∀ a : Fin 4,
    (criticalField G c o y d hBL hBR u U V hrL hrR t).gradient x a=
      (criticalField G c o y d hBL hBR u U V hrL hrR t).value x*rightConnectionFour G c o y d hBR u V t x a-
        leftConnectionFour G c o y d hBL u U t x a*(criticalField G c o y d hBL hBR u U V hrL hrR t).value x := by
  filter_upwards [critical_gradient_ae G c o y d hBL hBR u U V hrL hrR t,
    BoundedCriticalGaugeField.boundedValue_ae (value G c o y d hBL hBR u U V hrL hrR t)
      (value_orthogonal G c o y d hBL hBR u U V hrL hrR t),
    equation_four G c o y d hBL hBR u U V hrL hrR t] with x hd hv he
  intro a
  change (criticalField G c o y d hBL hBR u U V hrL hrR t).value x=_ at hv
  rw [congrArg (fun Z : CoefficientFiber rank => Z a) hd,hv]
  exact he a

theorem raw_weak_gradient (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) :
    WeakGradient (ball y d.radius) (GeometricTemporalCurvatureOverlap.overlap G c e hBL hBR u U V t)
      (criticalField G c o y d hBL hBR u U V hrL hrR t).gradient :=
  SmoothWeakGradient.weakGradient_congr
    (criticalField G c o y d hBL hBR u U V hrL hrR t).weak_gradient
    (critical_value_ae G c o y d hBL hBR u U V hrL hrR t) (EventuallyEq.refl _ _)


end
end YangMillsUniqueness.Geometry.GeometricSpatialOverlapGauge
