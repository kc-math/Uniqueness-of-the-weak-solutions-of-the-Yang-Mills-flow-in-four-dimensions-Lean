import YangMillsUniqueness.Geometry.GeometricSpatialOverlapGauge
import YangMillsUniqueness.Spatial.CriticalWeakCovariantTransfer
import YangMillsUniqueness.Spatial.CompactNativeSobolevGraph
import YangMillsUniqueness.Spatial.LocalWeakGradientUniqueness
import YangMillsUniqueness.Analysis.ConstructedCurvatureChartCovariant

/-! The SAME single-flow curvatures have covariant weak derivatives on a
literal common ball. Their actual C2-transport H1 graphs are identified
by value equality and uniqueness of the weak gradient. Both derivatives
of the tensor-index Jacobians remain in these graphs. -/
namespace YangMillsUniqueness.Geometry.GeometricCovariantCurvatureOverlap
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (x : Domain) (s : ℝ) : IsFiniteMeasure (domainMeasure (ball x s)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

section NativeGraph
variable {n : ℕ} {x : Domain} {s : ℝ}

def ofWeakGradient (q : Lp (MatrixFiber n) 2 (domainMeasure (ball x s)))
    (D : Lp (CoefficientFiber n) 2 (domainMeasure (ball x s)))
    (hw : WeakGradient (ball x s) q D) : SobolevTraceLinear.Space n x s :=
  CompactNativeSobolevGraph.ofWeakGradient q D hw

theorem ofWeakGradient_value (q : Lp (MatrixFiber n) 2 (domainMeasure (ball x s)))
    (D : Lp (CoefficientFiber n) 2 (domainMeasure (ball x s))) (hw : WeakGradient (ball x s) q D) :
    SobolevTraceLinear.graphValue (ofWeakGradient q D hw)=q := rfl

theorem ofWeakGradient_gradient (q : Lp (MatrixFiber n) 2 (domainMeasure (ball x s)))
    (D : Lp (CoefficientFiber n) 2 (domainMeasure (ball x s))) (hw : WeakGradient (ball x s) q D) :
    SobolevTraceLinear.graphGradient (ofWeakGradient q D hw)=D := rfl

theorem graph_eq_of_value_eq (z w : SobolevTraceLinear.Space n x s)
    (hv : SobolevTraceLinear.graphValue z=SobolevTraceLinear.graphValue w) : z=w := by
  have hw := SobolevTraceLinear.weak_gradient w
  rw [←hv] at hw
  have hD := LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball
    (SobolevTraceLinear.graphValue z) (SobolevTraceLinear.graphGradient z)
    (SobolevTraceLinear.graphGradient w) (SobolevTraceLinear.weak_gradient z) hw
  apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ
    (Lp (MatrixFiber n) 2 (domainMeasure (ball x s)))
    (Lp (CoefficientFiber n) 2 (domainMeasure (ball x s)))).injective
  exact Prod.ext hv hD
end NativeGraph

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
local notation "wL" => BundleOverlapWeakH1.leftWindow2 e
local notation "wR" => BundleOverlapWeakH1.rightWindow2 e
local notation "hL" => BundleOverlapBallRefinement.left_image o y bL bR rL rR d
local notation "hR" => BundleOverlapBallRefinement.right_image o y bL bR rL rR d
local notation "μ" => domainMeasure (ball y d.radius)

set_option linter.defProp false in
def leftSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (wL).chart (wL).chart.source :=
  ((ManifoldSobolevChart.transition_smooth (e).center (CompactBundleCover.centers i)).mono
    (e).left_source).congr (e).left_agrees
set_option linter.defProp false in
def rightSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (wR).chart (wR).chart.source :=
  ((ManifoldSobolevChart.transition_smooth (e).center (CompactBundleCover.centers j)).mono
    (e).right_source).congr (e).right_agrees

variable
  (hBL : ball bL rL⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
  (hBR : ball bR rR⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) j).U)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {PL : DiscreteRelativeGenerator.Node G bL rL} {PR : DiscreteRelativeGenerator.Node G bR rR}
  (U : GeometricBallTemporalCoulomb.Output G c i hBL u hT PL)
  (V : GeometricBallTemporalCoulomb.Output G c j hBR u hT PR)
  (hpositiveL : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bL
      (GeometricPhysicalBallPath.connectionPath G c i hBL u t))
  (hpositiveR : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bR
      (GeometricPhysicalBallPath.connectionPath G c j hBR u t))
  (hrL : 0<rL) (hrR : 0<rR)

def leftGraph (t : Icc (0 : ℝ) T) (a b : Fin 4) : SobolevTraceLinear.Space rank y d.radius :=
  ofWeakGradient
    (ConstructedCurvatureSmoothChart.value U wL (leftSmooth G c o y d) hL t a b)
    (ConstructedCurvatureSmoothChart.gradient U hpositiveL hrL wL (leftSmooth G c o y d) hL t a b)
    (ConstructedCurvatureSmoothChart.weakGradient U hpositiveL hrL wL (leftSmooth G c o y d) hL t a b)
def rightGraph (t : Icc (0 : ℝ) T) (a b : Fin 4) : SobolevTraceLinear.Space rank y d.radius :=
  ofWeakGradient
    (ConstructedCurvatureSmoothChart.value V wR (rightSmooth G c o y d) hR t a b)
    (ConstructedCurvatureSmoothChart.gradient V hpositiveR hrR wR (rightSmooth G c o y d) hR t a b)
    (ConstructedCurvatureSmoothChart.weakGradient V hpositiveR hrR wR (rightSmooth G c o y d) hR t a b)

theorem leftGraph_value_ae (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b : Fin 4) :
    SobolevTraceLinear.graphValue (leftGraph G c o y d hBL u U hpositiveL hrL t a b) =ᵐ[μ]
      fun x => GeometricTemporalCurvatureOverlap.leftCurvature G c e hBL hL u U t x a b := by
  have he := ConstructedCurvatureSmoothChart.tensor_value_at U wL (leftSmooth G c o y d) hL
    (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩)
  have he' : SmoothChartTwoFormCompatibility.tensor (ball y d.radius) 2
      (ConstructedCurvatureSmoothChart.value U wL (leftSmooth G c o y d) hL t)=
      GeometricTemporalCurvatureOverlap.leftCurvature G c e hBL hL u U t := by
    change SmoothChartTwoFormCompatibility.tensor (ball y d.radius) 2
      (ConstructedCurvatureSmoothChart.value U wL (leftSmooth G c o y d) hL t)=
      C2ChartOneForm.principalPull wL hL (U.node (projIcc 0 T hT.le (t : ℝ))).connection.curvature at he
    rw [show projIcc 0 T hT.le (t : ℝ)=t from projIcc_of_mem hT.le t.property] at he
    exact he
  filter_upwards [SmoothChartTwoFormCompatibility.tensor_ae (ball y d.radius) 2
    (ConstructedCurvatureSmoothChart.value U wL (leftSmooth G c o y d) hL t)] with x hx
  exact (hx a b).symm.trans (congrArg (fun Z : Lp (TensorFiber rank) 2 μ => Z x a b) he')

theorem rightGraph_value_ae (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b : Fin 4) :
    SobolevTraceLinear.graphValue (rightGraph G c o y d hBR u V hpositiveR hrR t a b) =ᵐ[μ]
      fun x => GeometricTemporalCurvatureOverlap.rightCurvature G c e hBR hR u V t x a b := by
  have he := ConstructedCurvatureSmoothChart.tensor_value_at V wR (rightSmooth G c o y d) hR
    (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩)
  have he' : SmoothChartTwoFormCompatibility.tensor (ball y d.radius) 2
      (ConstructedCurvatureSmoothChart.value V wR (rightSmooth G c o y d) hR t)=
      GeometricTemporalCurvatureOverlap.rightCurvature G c e hBR hR u V t := by
    change SmoothChartTwoFormCompatibility.tensor (ball y d.radius) 2
      (ConstructedCurvatureSmoothChart.value V wR (rightSmooth G c o y d) hR t)=
      C2ChartOneForm.principalPull wR hR (V.node (projIcc 0 T hT.le (t : ℝ))).connection.curvature at he
    rw [show projIcc 0 T hT.le (t : ℝ)=t from projIcc_of_mem hT.le t.property] at he
    exact he
  filter_upwards [SmoothChartTwoFormCompatibility.tensor_ae (ball y d.radius) 2
    (ConstructedCurvatureSmoothChart.value V wR (rightSmooth G c o y d) hR t)] with x hx
  exact (hx a b).symm.trans (congrArg (fun Z : Lp (TensorFiber rank) 2 μ => Z x a b) he')

local notation "S" => GeometricSpatialOverlapGauge.criticalField G c o y d hBL hBR u U V hrL hrR
local notation "AL" => GeometricSpatialOverlapGauge.leftConnectionFour G c o y d hBL u U
local notation "AR" => GeometricSpatialOverlapGauge.rightConnectionFour G c o y d hBR u V

theorem conjugate_left_eq_right (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b : Fin 4) :
    CriticalWeakCovariantTransfer.conjugate y d.positive (S t)
      (leftGraph G c o y d hBL u U hpositiveL hrL t a b)=
      rightGraph G c o y d hBR u V hpositiveR hrR t a b := by
  apply graph_eq_of_value_eq
  apply Lp.ext
  filter_upwards [CriticalWeakCovariantTransfer.value_ae y d.positive (S t)
      (leftGraph G c o y d hBL u U hpositiveL hrL t a b),
    leftGraph_value_ae G c o y d hBL u U hpositiveL hrL t ht a b,
    rightGraph_value_ae G c o y d hBR u V hpositiveR hrR t ht a b,
    GeometricSpatialOverlapGauge.critical_value_ae G c o y d hBL hBR u U V hrL hrR t,
    GeometricTemporalCurvatureOverlap.curvature_overlap_ae G c e hBL hBR hL hR u U V hrL hrR t]
    with x hc hl hr hs hF
  rw [hc,hl,hr,hs]
  exact (hF a b).symm

theorem gradient_overlap_ae (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b : Fin 4) :
    ∀ᵐ x ∂μ,∀ k : Fin 4,
      ConstructedCurvatureSmoothChart.gradient V hpositiveR hrR wR (rightSmooth G c o y d) hR t a b x k=
        MatrixFiber.transpose ((S t).gradient x k)*
          ConstructedCurvatureSmoothChart.value U wL (leftSmooth G c o y d) hL t a b x*
          (S t).value x+
        MatrixFiber.transpose ((S t).value x)*
          ConstructedCurvatureSmoothChart.gradient U hpositiveL hrL wL (leftSmooth G c o y d) hL t a b x k*
          (S t).value x+
        MatrixFiber.transpose ((S t).value x)*
          ConstructedCurvatureSmoothChart.value U wL (leftSmooth G c o y d) hL t a b x*
          (S t).gradient x k := by
  have he := congrArg SobolevTraceLinear.graphGradient
    (conjugate_left_eq_right G c o y d hBL hBR u U V hpositiveL hpositiveR hrL hrR t ht a b)
  filter_upwards [CriticalWeakCovariantTransfer.gradient_ae y d.positive (S t)
    (leftGraph G c o y d hBL u U hpositiveL hrL t a b)] with x hx
  intro k
  exact (congrArg (fun Z : Lp (CoefficientFiber rank) 2 μ => Z x k) he).symm.trans (hx k)

def leftCovariant (t : Icc (0 : ℝ) T) (a b : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  CriticalWeakCovariantTransfer.covariant y d.positive (AL t)
    (leftGraph G c o y d hBL u U hpositiveL hrL t a b)
def rightCovariant (t : Icc (0 : ℝ) T) (a b : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  CriticalWeakCovariantTransfer.covariant y d.positive (AR t)
    (rightGraph G c o y d hBR u V hpositiveR hrR t a b)

theorem leftCovariant_eq_native (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    leftCovariant G c o y d hBL u U hpositiveL hrL t a b=
      ConstructedCurvatureChartCovariant.covariant U hpositiveL hrL wL (leftSmooth G c o y d) hL t a b := by
  have hF : ThirdSobolevH1Multiplier.testFour y d.positive
      (leftGraph G c o y d hBL u U hpositiveL hrL t a b)=
      ConstructedCurvatureSmoothChart.critical U hpositiveL hrL wL (leftSmooth G c o y d) hL t a b := by
    apply Lp.ext
    exact (ThirdSobolevH1Multiplier.testFour_ae y d.positive
      (leftGraph G c o y d hBL u U hpositiveL hrL t a b)).trans
      (ConstructedCurvatureSmoothChart.critical_compatible U hpositiveL hrL wL
        (leftSmooth G c o y d) hL t a b).symm
  have hA : ConstructedCurvatureChartCovariant.connectionFour U wL hL t=AL t := by
    change ConstructedGaugeChartSobolev.connectionFour (e).leftWindow hL U (projIcc 0 T hT.le t)=_
    rw [projIcc_of_mem hT.le t.property]
    rfl
  let D : Lp (CoefficientFiber rank) 2 μ :=
    ConstructedCurvatureSmoothChart.gradient U hpositiveL hrL wL (leftSmooth G c o y d) hL t a b
  change D+
      WeakNeumannSolver.bracketL μ (AL t) (ThirdSobolevH1Multiplier.testFour y d.positive
        (leftGraph G c o y d hBL u U hpositiveL hrL t a b))=
    D+
      WeakNeumannSolver.bracketL μ (ConstructedCurvatureChartCovariant.connectionFour U wL hL t)
        (ConstructedCurvatureSmoothChart.critical U hpositiveL hrL wL (leftSmooth G c o y d) hL t a b)
  exact congrArg₂ (fun (A : Lp (CoefficientFiber rank) 4 μ) (F : Lp (MatrixFiber rank) 4 μ) =>
    D+WeakNeumannSolver.bracketL μ A F) hA.symm hF

theorem rightCovariant_eq_native (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    rightCovariant G c o y d hBR u V hpositiveR hrR t a b=
      ConstructedCurvatureChartCovariant.covariant V hpositiveR hrR wR (rightSmooth G c o y d) hR t a b := by
  have hF : ThirdSobolevH1Multiplier.testFour y d.positive
      (rightGraph G c o y d hBR u V hpositiveR hrR t a b)=
      ConstructedCurvatureSmoothChart.critical V hpositiveR hrR wR (rightSmooth G c o y d) hR t a b := by
    apply Lp.ext
    exact (ThirdSobolevH1Multiplier.testFour_ae y d.positive
      (rightGraph G c o y d hBR u V hpositiveR hrR t a b)).trans
      (ConstructedCurvatureSmoothChart.critical_compatible V hpositiveR hrR wR
        (rightSmooth G c o y d) hR t a b).symm
  have hA : ConstructedCurvatureChartCovariant.connectionFour V wR hR t=AR t := by
    change ConstructedGaugeChartSobolev.connectionFour (e).rightWindow hR V (projIcc 0 T hT.le t)=_
    rw [projIcc_of_mem hT.le t.property]
    rfl
  let D : Lp (CoefficientFiber rank) 2 μ :=
    ConstructedCurvatureSmoothChart.gradient V hpositiveR hrR wR (rightSmooth G c o y d) hR t a b
  change D+
      WeakNeumannSolver.bracketL μ (AR t) (ThirdSobolevH1Multiplier.testFour y d.positive
        (rightGraph G c o y d hBR u V hpositiveR hrR t a b))=
    D+
      WeakNeumannSolver.bracketL μ (ConstructedCurvatureChartCovariant.connectionFour V wR hR t)
        (ConstructedCurvatureSmoothChart.critical V hpositiveR hrR wR (rightSmooth G c o y d) hR t a b)
  exact congrArg₂ (fun (A : Lp (CoefficientFiber rank) 4 μ) (F : Lp (MatrixFiber rank) 4 μ) =>
    D+WeakNeumannSolver.bracketL μ A F) hA.symm hF

theorem covariant_eq (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b : Fin 4) :
    rightCovariant G c o y d hBR u V hpositiveR hrR t a b=
      FixedOrthogonalConjugation.coefficient (BoundedCriticalFieldAlgebra.valueTwo y (S t))
        (CriticalWeakCovariantTransfer.orthogonalTwo y (S t)
          (GeometricSpatialOverlapGauge.critical_orthogonal G c o y d hBL hBR u U V hrL hrR t))
        (leftCovariant G c o y d hBL u U hpositiveL hrL t a b) := by
  have he := CriticalWeakCovariantTransfer.covariant_eq y d.positive (S t)
    (GeometricSpatialOverlapGauge.critical_orthogonal G c o y d hBL hBR u U V hrL hrR t)
    (AL t) (AR t)
    (GeometricSpatialOverlapGauge.critical_equation G c o y d hBL hBR u U V hrL hrR t)
    (leftGraph G c o y d hBL u U hpositiveL hrL t a b)
  rw [conjugate_left_eq_right G c o y d hBL hBR u U V hpositiveL hpositiveR hrL hrR t ht a b] at he
  exact he

theorem norm_covariant (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b : Fin 4) :
    ‖rightCovariant G c o y d hBR u V hpositiveR hrR t a b‖=
      ‖leftCovariant G c o y d hBL u U hpositiveL hrL t a b‖ := by
  have he := CriticalWeakCovariantTransfer.norm_covariant y d.positive (S t)
    (GeometricSpatialOverlapGauge.critical_orthogonal G c o y d hBL hBR u U V hrL hrR t)
    (AL t) (AR t)
    (GeometricSpatialOverlapGauge.critical_equation G c o y d hBL hBR u U V hrL hrR t)
    (leftGraph G c o y d hBL u U hpositiveL hrL t a b)
  rw [conjugate_left_eq_right G c o y d hBL hBR u U V hpositiveL hpositiveR hrL hrR t ht a b] at he
  exact he

theorem covariant_ae (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b : Fin 4) :
    ∀ᵐ x ∂μ,∀ k : Fin 4,
      rightCovariant G c o y d hBR u V hpositiveR hrR t a b x k=
        MatrixFiber.transpose (GeometricTemporalCurvatureOverlap.overlap G c e hBL hBR u U V t x)*
          leftCovariant G c o y d hBL u U hpositiveL hrL t a b x k*
          GeometricTemporalCurvatureOverlap.overlap G c e hBL hBR u U V t x := by
  have he := covariant_eq G c o y d hBL hBR u U V hpositiveL hpositiveR hrL hrR t ht a b
  filter_upwards [FixedOrthogonalConjugation.coefficient_ae (BoundedCriticalFieldAlgebra.valueTwo y (S t))
      (CriticalWeakCovariantTransfer.orthogonalTwo y (S t)
        (GeometricSpatialOverlapGauge.critical_orthogonal G c o y d hBL hBR u U V hrL hrR t))
      (leftCovariant G c o y d hBL u U hpositiveL hrL t a b),
    BoundedCriticalFieldAlgebra.valueTwo_ae y (S t),
    GeometricSpatialOverlapGauge.critical_value_ae G c o y d hBL hBR u U V hrL hrR t] with x hc hv hs
  intro k
  have hx := (congrArg (fun Z : Lp (CoefficientFiber rank) 2 μ => Z x k) he).trans
    (congrArg (fun Z : CoefficientFiber rank => Z k) hc)
  change rightCovariant G c o y d hBR u V hpositiveR hrR t a b x k=
    MatrixFiber.transpose (BoundedCriticalFieldAlgebra.valueTwo y (S t) x)*
      leftCovariant G c o y d hBL u U hpositiveL hrL t a b x k*
      BoundedCriticalFieldAlgebra.valueTwo y (S t) x at hx
  rw [hv,hs] at hx
  exact hx

theorem norm_native_covariant (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b : Fin 4) :
    ‖ConstructedCurvatureChartCovariant.covariant V hpositiveR hrR wR (rightSmooth G c o y d) hR t a b‖=
      ‖ConstructedCurvatureChartCovariant.covariant U hpositiveL hrL wL (leftSmooth G c o y d) hL t a b‖ := by
  rw [←leftCovariant_eq_native G c o y d hBL u U hpositiveL hrL t a b,
    ←rightCovariant_eq_native G c o y d hBR u V hpositiveR hrR t a b]
  exact norm_covariant G c o y d hBL hBR u U V hpositiveL hpositiveR hrL hrR t ht a b

end
end YangMillsUniqueness.Geometry.GeometricCovariantCurvatureOverlap
