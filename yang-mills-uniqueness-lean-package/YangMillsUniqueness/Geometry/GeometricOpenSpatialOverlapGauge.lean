import YangMillsUniqueness.Spatial.OpenCriticalWeakCovariantTransfer
import YangMillsUniqueness.Geometry.GeometricSpatialOverlapGauge
import YangMillsUniqueness.Geometry.GeometricCurvatureOverlapEnergy

/-! The SAME actual raw overlap gauge has its genuine critical weak
spatial derivative on the ENTIRE admitted open overlap. Interior balls
are used only for distributional locality; no finite subcover or domain
Sobolev embedding is used. -/
namespace YangMillsUniqueness.Geometry.GeometricOpenSpatialOverlapGauge
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {i j : Index G c} (o : GeometricTemporalCurvatureOverlap.Overlap G c i j)
  {bL bR : Domain} {rL rR : ℝ}
  (hBL : ball bL rL⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
  (hBR : ball bR rR⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) j).U)
  (hwL : o.leftWindow.image⊆ball bL rL) (hwR : o.rightWindow.image⊆ball bR rR)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {PL : DiscreteRelativeGenerator.Node G bL rL} {PR : DiscreteRelativeGenerator.Node G bR rR}
  (U : GeometricBallTemporalCoulomb.Output G c i hBL u hT PL)
  (V : GeometricBallTemporalCoulomb.Output G c j hBR u hT PR)
local notation "μ" => domainMeasure o.U
local instance finite_overlap : IsFiniteMeasure μ := o.leftWindow.source_finite

def leftConnectionFour (t : Icc (0 : ℝ) T) : Lp (CoefficientFiber rank) 4 μ :=
  ConstructedGaugeChartSobolev.connectionFour o.leftWindow hwL U t

def rightConnectionFour (t : Icc (0 : ℝ) T) : Lp (CoefficientFiber rank) 4 μ :=
  ConstructedGaugeChartSobolev.connectionFour o.rightWindow hwR V t

/-- This is the existing native class for the SAME single flow in slot 0.
Both slots of the generic four-output constructor use the literal u,U,V. -/
def value (t : Icc (0 : ℝ) T) : Lp (MatrixFiber rank) 2 μ :=
  GeometricCurvatureOverlapEnergy.overlapClass G c o hBL hBR hwL hwR
    (fun _ : Fin 2 => u) (fun _ => U) (fun _ => V) 0 t

theorem value_ae (t : Icc (0 : ℝ) T) : value G c o hBL hBR hwL hwR u U V t =ᵐ[μ]
    GeometricTemporalCurvatureOverlap.overlap G c o hBL hBR u U V t :=
  GeometricCurvatureOverlapEnergy.overlapClass_geometric_ae G c o hBL hBR hwL hwR
    (fun _ : Fin 2 => u) (fun _ => U) (fun _ => V) 0 t

theorem value_orthogonal (t : Icc (0 : ℝ) T) : ∀ᵐ x ∂μ,
    value G c o hBL hBR hwL hwR u U V t x*
      MatrixFiber.transpose (value G c o hBL hBR hwL hwR u U V t x)=1 :=
  GeometricCurvatureOverlapEnergy.overlapClass_orthogonal G c o hBL hBR hwL hwR
    (fun _ : Fin 2 => u) (fun _ => U) (fun _ => V) 0 t

def gradientFour (t : Icc (0 : ℝ) T) : Lp (CoefficientFiber rank) 4 μ :=
  OrthogonalLpAction.firstOrder (Lp.aestronglyMeasurable (value G c o hBL hBR hwL hwR u U V t))
    (value_orthogonal G c o hBL hBR hwL hwR u U V t)
    (leftConnectionFour G c o hBL hwL u U t) (rightConnectionFour G c o hBR hwR u V t)

theorem gradientFour_ae (t : Icc (0 : ℝ) T) : ∀ᵐ x ∂μ,∀ a : Fin 4,
    gradientFour G c o hBL hBR hwL hwR u U V t x a=
      value G c o hBL hBR hwL hwR u U V t x*rightConnectionFour G c o hBR hwR u V t x a-
        leftConnectionFour G c o hBL hwL u U t x a*value G c o hBL hBR hwL hwR u U V t x :=
  OrthogonalLpAction.firstOrder_ae (Lp.aestronglyMeasurable (value G c o hBL hBR hwL hwR u U V t))
    (value_orthogonal G c o hBL hBR hwL hwR u U V t)
    (leftConnectionFour G c o hBL hwL u U t) (rightConnectionFour G c o hBR hwR u V t)

variable (y : Domain) (d : BundleOverlapBallRefinement.Data o y bL bR rL rR)
local notation "e" => BundleOverlapBallRefinement.window o y bL bR rL rR d
local notation "hL" => BundleOverlapBallRefinement.left_image o y bL bR rL rR d
local notation "hR" => BundleOverlapBallRefinement.right_image o y bL bR rL rR d
local notation "ν" => domainMeasure (ball y d.radius)

theorem raw_refinement (t : Icc (0 : ℝ) T) :
    GeometricTemporalCurvatureOverlap.overlap G c e hBL hBR u U V t=
      GeometricTemporalCurvatureOverlap.overlap G c o hBL hBR u U V t := rfl

theorem leftConnection_refinement_ae (t : Icc (0 : ℝ) T) :
    GeometricSpatialOverlapGauge.leftConnectionFour G c o y d hBL u U t =ᵐ[ν]
      leftConnectionFour G c o hBL hwL u U t := by
  have hμ : ν≤μ := Measure.restrict_mono (BundleOverlapBallRefinement.window_subset o y bL bR rL rR d) le_rfl
  have hglobal := NonlinearChartDifferential.pullL_ae o.leftWindow
    (ConstructedGaugeChart.image_measure_le o.leftWindow hwL) 4 (by norm_num) (U.node t).connection.four
  have hlocal := NonlinearChartDifferential.pullL_ae (e).leftWindow
    (ConstructedGaugeChart.image_measure_le (e).leftWindow hL) 4 (by norm_num) (U.node t).connection.four
  filter_upwards [hlocal,hglobal.filter_mono (ae_mono hμ)] with x hl hg
  exact hl.trans hg.symm

theorem rightConnection_refinement_ae (t : Icc (0 : ℝ) T) :
    GeometricSpatialOverlapGauge.rightConnectionFour G c o y d hBR u V t =ᵐ[ν]
      rightConnectionFour G c o hBR hwR u V t := by
  have hμ : ν≤μ := Measure.restrict_mono (BundleOverlapBallRefinement.window_subset o y bL bR rL rR d) le_rfl
  have hglobal := NonlinearChartDifferential.pullL_ae o.rightWindow
    (ConstructedGaugeChart.image_measure_le o.rightWindow hwR) 4 (by norm_num) (V.node t).connection.four
  have hlocal := NonlinearChartDifferential.pullL_ae (e).rightWindow
    (ConstructedGaugeChart.image_measure_le (e).rightWindow hR) 4 (by norm_num) (V.node t).connection.four
  filter_upwards [hlocal,hglobal.filter_mono (ae_mono hμ)] with x hl hg
  exact hl.trans hg.symm

theorem local_gradient_eq_ae (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) :
    (GeometricSpatialOverlapGauge.criticalField G c o y d hBL hBR u U V hrL hrR t).gradient =ᵐ[ν]
      gradientFour G c o hBL hBR hwL hwR u U V t := by
  have hμ : ν≤μ := Measure.restrict_mono (BundleOverlapBallRefinement.window_subset o y bL bR rL rR d) le_rfl
  filter_upwards [GeometricSpatialOverlapGauge.critical_equation G c o y d hBL hBR u U V hrL hrR t,
    GeometricSpatialOverlapGauge.critical_value_ae G c o y d hBL hBR u U V hrL hrR t,
    leftConnection_refinement_ae G c o hBL hwL u U y d t,
    rightConnection_refinement_ae G c o hBR hwR u V y d t,
    (gradientFour_ae G c o hBL hBR hwL hwR u U V t).filter_mono (ae_mono hμ),
    (value_ae G c o hBL hBR hwL hwR u U V t).filter_mono (ae_mono hμ)]
    with x he hv hl hr hd hq
  apply PiLp.ext
  intro a
  rw [he a,hd a,hl,hr]
  change (GeometricSpatialOverlapGauge.criticalField G c o y d hBL hBR u U V hrL hrR t).value x=
    GeometricTemporalCurvatureOverlap.overlap G c o hBL hBR u U V t x at hv
  rw [hv,hq]

omit y d in
theorem raw_weak_gradient (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) :
    WeakGradient o.U (GeometricTemporalCurvatureOverlap.overlap G c o hBL hBR u U V t)
      (gradientFour G c o hBL hBR hwL hwR u U V t) := by
  apply WeakGradientOpenLocalization.of_open_neighborhoods
  intro x hx
  let d := BundleOverlapBallRefinement.choose o x bL bR rL rR hx
    (hwL ⟨x,hx,rfl⟩) (hwR ⟨x,hx,rfl⟩)
  refine ⟨ball x d.radius,isOpen_ball,mem_ball_self d.positive,?_⟩
  apply SmoothWeakGradient.weakGradient_congr
    (GeometricSpatialOverlapGauge.raw_weak_gradient G c o x d hBL hBR u U V hrL hrR t)
    (EventuallyEq.refl _ _)
  exact local_gradient_eq_ae G c o hBL hBR hwL hwR u U V x d hrL hrR t


omit y d in
def criticalField (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) :
    OpenCriticalWeakCovariantTransfer.Field rank o.U where
  value := OpenCriticalWeakCovariantTransfer.boundedValue
    (value G c o hBL hBR hwL hwR u U V t) (value_orthogonal G c o hBL hBR hwL hwR u U V t)
  gradient := gradientFour G c o hBL hBR hwL hwR u U V t
  weak_gradient := SmoothWeakGradient.weakGradient_congr
    (raw_weak_gradient G c o hBL hBR hwL hwR u U V hrL hrR t)
    ((OpenCriticalWeakCovariantTransfer.boundedValue_ae
      (value G c o hBL hBR hwL hwR u U V t) (value_orthogonal G c o hBL hBR hwL hwR u U V t)).trans
      (value_ae G c o hBL hBR hwL hwR u U V t)).symm
    (EventuallyEq.refl _ _)

omit y d in
theorem critical_value_ae (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) :
    (criticalField G c o hBL hBR hwL hwR u U V hrL hrR t).value =ᵐ[μ]
      GeometricTemporalCurvatureOverlap.overlap G c o hBL hBR u U V t :=
  (OpenCriticalWeakCovariantTransfer.boundedValue_ae
    (value G c o hBL hBR hwL hwR u U V t) (value_orthogonal G c o hBL hBR hwL hwR u U V t)).trans
    (value_ae G c o hBL hBR hwL hwR u U V t)

omit y d in
theorem critical_orthogonal (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) : ∀ᵐ x ∂μ,
    (criticalField G c o hBL hBR hwL hwR u U V hrL hrR t).value x*
      MatrixFiber.transpose ((criticalField G c o hBL hBR hwL hwR u U V hrL hrR t).value x)=1 := by
  filter_upwards [critical_value_ae G c o hBL hBR hwL hwR u U V hrL hrR t,
    GeometricTemporalCurvatureOverlap.overlap_orthogonal G c o hBL hBR hwL hwR u U V t] with x hv ho
  rw [hv]
  exact ho.1

omit y d in
theorem critical_equation (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) : ∀ᵐ x ∂μ,∀ a : Fin 4,
    (criticalField G c o hBL hBR hwL hwR u U V hrL hrR t).gradient x a=
      (criticalField G c o hBL hBR hwL hwR u U V hrL hrR t).value x*
        rightConnectionFour G c o hBR hwR u V t x a-
      leftConnectionFour G c o hBL hwL u U t x a*
        (criticalField G c o hBL hBR hwL hwR u U V hrL hrR t).value x := by
  filter_upwards [gradientFour_ae G c o hBL hBR hwL hwR u U V t,
    OpenCriticalWeakCovariantTransfer.boundedValue_ae
      (value G c o hBL hBR hwL hwR u U V t) (value_orthogonal G c o hBL hBR hwL hwR u U V t)]
    with x hd hv
  intro a
  change (criticalField G c o hBL hBR hwL hwR u U V hrL hrR t).value x=
    value G c o hBL hBR hwL hwR u U V t x at hv
  rw [hv]
  exact hd a

omit y d in
theorem norm_critical_gradient_le (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) :
    ‖(criticalField G c o hBL hBR hwL hwR u U V hrL hrR t).gradient‖≤
      ‖rightConnectionFour G c o hBR hwR u V t‖+‖leftConnectionFour G c o hBL hwL u U t‖ :=
  OrthogonalLpAction.norm_firstOrder_le (Lp.aestronglyMeasurable (value G c o hBL hBR hwL hwR u U V t))
    (value_orthogonal G c o hBL hBR hwL hwR u U V t)
    (leftConnectionFour G c o hBL hwL u U t) (rightConnectionFour G c o hBR hwR u V t)

end
end YangMillsUniqueness.Geometry.GeometricOpenSpatialOverlapGauge
