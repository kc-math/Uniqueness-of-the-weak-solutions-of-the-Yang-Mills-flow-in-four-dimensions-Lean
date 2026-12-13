import YangMillsUniqueness.Geometry.GeometricOpenSpatialOverlapGauge
import YangMillsUniqueness.Analysis.ConstructedCurvatureChartCovariant

/-! Actual single-flow weak covariant curvature transfer on the entire
admitted open overlap. The source graphs retain BOTH two-form Jacobians
and BOTH chart-Hessian terms. All derivatives/norms use the same common
coordinate basis and its actual restricted Euclidean measure. -/
namespace YangMillsUniqueness.Geometry.GeometricOpenCovariantCurvatureOverlap
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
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
local notation "wL" => BundleOverlapWeakH1.leftWindow2 o
local notation "wR" => BundleOverlapWeakH1.rightWindow2 o
local instance finite_overlap : IsFiniteMeasure μ := o.leftWindow.source_finite

set_option linter.defProp false in
def leftSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (wL).chart (wL).chart.source :=
  ((ManifoldSobolevChart.transition_smooth o.center (CompactBundleCover.centers i)).mono o.left_source).congr o.left_agrees

set_option linter.defProp false in
def rightSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (wR).chart (wR).chart.source :=
  ((ManifoldSobolevChart.transition_smooth o.center (CompactBundleCover.centers j)).mono o.right_source).congr o.right_agrees

variable
  (hpositiveL : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bL
      (GeometricPhysicalBallPath.connectionPath G c i hBL u t))
  (hpositiveR : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bR
      (GeometricPhysicalBallPath.connectionPath G c j hBR u t))
  (hrL : 0<rL) (hrR : 0<rR)

def leftGraph (t : Icc (0 : ℝ) T) (a b : Fin 4) : OpenCriticalWeakCovariantTransfer.Graph rank o.U where
  value := ConstructedCurvatureSmoothChart.value U wL (leftSmooth G c o) hwL t a b
  four := ConstructedCurvatureSmoothChart.critical U hpositiveL hrL wL (leftSmooth G c o) hwL t a b
  four_ae := ConstructedCurvatureSmoothChart.critical_compatible U hpositiveL hrL wL (leftSmooth G c o) hwL t a b
  gradient := ConstructedCurvatureSmoothChart.gradient U hpositiveL hrL wL (leftSmooth G c o) hwL t a b
  weak_gradient := ConstructedCurvatureSmoothChart.weakGradient U hpositiveL hrL wL (leftSmooth G c o) hwL t a b

def rightGraph (t : Icc (0 : ℝ) T) (a b : Fin 4) : OpenCriticalWeakCovariantTransfer.Graph rank o.U where
  value := ConstructedCurvatureSmoothChart.value V wR (rightSmooth G c o) hwR t a b
  four := ConstructedCurvatureSmoothChart.critical V hpositiveR hrR wR (rightSmooth G c o) hwR t a b
  four_ae := ConstructedCurvatureSmoothChart.critical_compatible V hpositiveR hrR wR (rightSmooth G c o) hwR t a b
  gradient := ConstructedCurvatureSmoothChart.gradient V hpositiveR hrR wR (rightSmooth G c o) hwR t a b
  weak_gradient := ConstructedCurvatureSmoothChart.weakGradient V hpositiveR hrR wR (rightSmooth G c o) hwR t a b

theorem leftGraph_value_ae (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b : Fin 4) :
    (leftGraph G c o hBL hwL u U hpositiveL hrL t a b).value =ᵐ[μ]
      fun x => GeometricTemporalCurvatureOverlap.leftCurvature G c o hBL hwL u U t x a b := by
  have he := ConstructedCurvatureSmoothChart.tensor_value_at U wL (leftSmooth G c o) hwL
    (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩)
  have he' : SmoothChartTwoFormCompatibility.tensor o.U 2
      (ConstructedCurvatureSmoothChart.value U wL (leftSmooth G c o) hwL t)=
      GeometricTemporalCurvatureOverlap.leftCurvature G c o hBL hwL u U t := by
    change SmoothChartTwoFormCompatibility.tensor o.U 2
      (ConstructedCurvatureSmoothChart.value U wL (leftSmooth G c o) hwL t)=
      C2ChartOneForm.principalPull wL hwL (U.node (projIcc 0 T hT.le (t : ℝ))).connection.curvature at he
    rw [show projIcc 0 T hT.le (t : ℝ)=t from projIcc_of_mem hT.le t.property] at he
    exact he
  filter_upwards [SmoothChartTwoFormCompatibility.tensor_ae o.U 2
    (ConstructedCurvatureSmoothChart.value U wL (leftSmooth G c o) hwL t)] with x hx
  exact (hx a b).symm.trans (congrArg (fun Z : Lp (TensorFiber rank) 2 μ => Z x a b) he')

theorem rightGraph_value_ae (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b : Fin 4) :
    (rightGraph G c o hBR hwR u V hpositiveR hrR t a b).value =ᵐ[μ]
      fun x => GeometricTemporalCurvatureOverlap.rightCurvature G c o hBR hwR u V t x a b := by
  have he := ConstructedCurvatureSmoothChart.tensor_value_at V wR (rightSmooth G c o) hwR
    (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩)
  have he' : SmoothChartTwoFormCompatibility.tensor o.U 2
      (ConstructedCurvatureSmoothChart.value V wR (rightSmooth G c o) hwR t)=
      GeometricTemporalCurvatureOverlap.rightCurvature G c o hBR hwR u V t := by
    change SmoothChartTwoFormCompatibility.tensor o.U 2
      (ConstructedCurvatureSmoothChart.value V wR (rightSmooth G c o) hwR t)=
      C2ChartOneForm.principalPull wR hwR (V.node (projIcc 0 T hT.le (t : ℝ))).connection.curvature at he
    rw [show projIcc 0 T hT.le (t : ℝ)=t from projIcc_of_mem hT.le t.property] at he
    exact he
  filter_upwards [SmoothChartTwoFormCompatibility.tensor_ae o.U 2
    (ConstructedCurvatureSmoothChart.value V wR (rightSmooth G c o) hwR t)] with x hx
  exact (hx a b).symm.trans (congrArg (fun Z : Lp (TensorFiber rank) 2 μ => Z x a b) he')

local notation "S" => GeometricOpenSpatialOverlapGauge.criticalField G c o hBL hBR hwL hwR u U V hrL hrR
local notation "AL" => GeometricOpenSpatialOverlapGauge.leftConnectionFour G c o hBL hwL u U
local notation "AR" => GeometricOpenSpatialOverlapGauge.rightConnectionFour G c o hBR hwR u V

theorem value_conjugation_ae (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b : Fin 4) :
    (rightGraph G c o hBR hwR u V hpositiveR hrR t a b).value =ᵐ[μ] fun x =>
      MatrixFiber.transpose ((S t).value x)*(leftGraph G c o hBL hwL u U hpositiveL hrL t a b).value x*(S t).value x := by
  filter_upwards [leftGraph_value_ae G c o hBL hwL u U hpositiveL hrL t ht a b,
    rightGraph_value_ae G c o hBR hwR u V hpositiveR hrR t ht a b,
    GeometricOpenSpatialOverlapGauge.critical_value_ae G c o hBL hBR hwL hwR u U V hrL hrR t,
    GeometricTemporalCurvatureOverlap.curvature_overlap_ae G c o hBL hBR hwL hwR u U V hrL hrR t]
    with x hl hr hs hF
  rw [hl,hr,hs]
  exact hF a b

theorem gradient_overlap_ae (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b : Fin 4) :
    ∀ᵐ x ∂μ,∀ k : Fin 4,
      ConstructedCurvatureSmoothChart.gradient V hpositiveR hrR wR (rightSmooth G c o) hwR t a b x k=
        MatrixFiber.transpose ((S t).gradient x k)*
          ConstructedCurvatureSmoothChart.value U wL (leftSmooth G c o) hwL t a b x*(S t).value x+
        MatrixFiber.transpose ((S t).value x)*
          ConstructedCurvatureSmoothChart.gradient U hpositiveL hrL wL (leftSmooth G c o) hwL t a b x k*(S t).value x+
        MatrixFiber.transpose ((S t).value x)*
          ConstructedCurvatureSmoothChart.value U wL (leftSmooth G c o) hwL t a b x*(S t).gradient x k := by
  have hv : (rightGraph G c o hBR hwR u V hpositiveR hrR t a b).value=
      (OpenCriticalWeakCovariantTransfer.conjugate o.open_patch (S t)
        (leftGraph G c o hBL hwL u U hpositiveL hrL t a b)).value :=
    Lp.ext ((value_conjugation_ae G c o hBL hBR hwL hwR u U V hpositiveL hpositiveR hrL hrR t ht a b).trans
      (OpenCriticalWeakCovariantTransfer.value_ae o.open_patch (S t)
        (leftGraph G c o hBL hwL u U hpositiveL hrL t a b)).symm)
  have he := OpenCriticalWeakCovariantTransfer.gradient_eq_of_value o.open_patch
    (rightGraph G c o hBR hwR u V hpositiveR hrR t a b)
    (OpenCriticalWeakCovariantTransfer.conjugate o.open_patch (S t)
      (leftGraph G c o hBL hwL u U hpositiveL hrL t a b)) hv
  filter_upwards [OpenCriticalWeakCovariantTransfer.gradient_ae o.open_patch (S t)
    (leftGraph G c o hBL hwL u U hpositiveL hrL t a b)] with x hx
  intro k
  exact (congrArg (fun Z : Lp (CoefficientFiber rank) 2 μ => Z x k) he).trans (hx k)

def leftCovariant (t : Icc (0 : ℝ) T) (a b : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  OpenCriticalWeakCovariantTransfer.covariant (AL t) (leftGraph G c o hBL hwL u U hpositiveL hrL t a b)

def rightCovariant (t : Icc (0 : ℝ) T) (a b : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  OpenCriticalWeakCovariantTransfer.covariant (AR t) (rightGraph G c o hBR hwR u V hpositiveR hrR t a b)

theorem leftCovariant_eq_native (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    leftCovariant G c o hBL hwL u U hpositiveL hrL t a b=
      ConstructedCurvatureChartCovariant.covariant U hpositiveL hrL wL (leftSmooth G c o) hwL t a b := by
  have hA : ConstructedCurvatureChartCovariant.connectionFour U wL hwL t=AL t := by
    change ConstructedGaugeChartSobolev.connectionFour o.leftWindow hwL U (projIcc 0 T hT.le t)=_
    rw [projIcc_of_mem hT.le t.property]
    rfl
  let D : Lp (CoefficientFiber rank) 2 μ :=
    ConstructedCurvatureSmoothChart.gradient U hpositiveL hrL wL (leftSmooth G c o) hwL t a b
  let F : Lp (MatrixFiber rank) 4 μ :=
    ConstructedCurvatureSmoothChart.critical U hpositiveL hrL wL (leftSmooth G c o) hwL t a b
  change D+WeakNeumannSolver.bracketL μ (AL t) F=
    D+WeakNeumannSolver.bracketL μ (ConstructedCurvatureChartCovariant.connectionFour U wL hwL t) F
  exact congrArg (fun A : Lp (CoefficientFiber rank) 4 μ => D+WeakNeumannSolver.bracketL μ A F) hA.symm

theorem rightCovariant_eq_native (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    rightCovariant G c o hBR hwR u V hpositiveR hrR t a b=
      ConstructedCurvatureChartCovariant.covariant V hpositiveR hrR wR (rightSmooth G c o) hwR t a b := by
  have hA : ConstructedCurvatureChartCovariant.connectionFour V wR hwR t=AR t := by
    change ConstructedGaugeChartSobolev.connectionFour o.rightWindow hwR V (projIcc 0 T hT.le t)=_
    rw [projIcc_of_mem hT.le t.property]
    rfl
  let D : Lp (CoefficientFiber rank) 2 μ :=
    ConstructedCurvatureSmoothChart.gradient V hpositiveR hrR wR (rightSmooth G c o) hwR t a b
  let F : Lp (MatrixFiber rank) 4 μ :=
    ConstructedCurvatureSmoothChart.critical V hpositiveR hrR wR (rightSmooth G c o) hwR t a b
  change D+WeakNeumannSolver.bracketL μ (AR t) F=
    D+WeakNeumannSolver.bracketL μ (ConstructedCurvatureChartCovariant.connectionFour V wR hwR t) F
  exact congrArg (fun A : Lp (CoefficientFiber rank) 4 μ => D+WeakNeumannSolver.bracketL μ A F) hA.symm

theorem covariant_eq (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b : Fin 4) :
    rightCovariant G c o hBR hwR u V hpositiveR hrR t a b=
      FixedOrthogonalConjugation.coefficient (OpenCriticalWeakCovariantTransfer.valueTwo (S t))
        (OpenCriticalWeakCovariantTransfer.orthogonalTwo (S t)
          (GeometricOpenSpatialOverlapGauge.critical_orthogonal G c o hBL hBR hwL hwR u U V hrL hrR t))
        (leftCovariant G c o hBL hwL u U hpositiveL hrL t a b) :=
  OpenCriticalWeakCovariantTransfer.covariant_eq_of_value_ae o.open_patch (S t)
    (GeometricOpenSpatialOverlapGauge.critical_orthogonal G c o hBL hBR hwL hwR u U V hrL hrR t)
    (AL t) (AR t) (GeometricOpenSpatialOverlapGauge.critical_equation G c o hBL hBR hwL hwR u U V hrL hrR t)
    (leftGraph G c o hBL hwL u U hpositiveL hrL t a b) (rightGraph G c o hBR hwR u V hpositiveR hrR t a b)
    (value_conjugation_ae G c o hBL hBR hwL hwR u U V hpositiveL hpositiveR hrL hrR t ht a b)

theorem norm_covariant (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b : Fin 4) :
    ‖rightCovariant G c o hBR hwR u V hpositiveR hrR t a b‖=
      ‖leftCovariant G c o hBL hwL u U hpositiveL hrL t a b‖ := by
  rw [covariant_eq G c o hBL hBR hwL hwR u U V hpositiveL hpositiveR hrL hrR t ht a b,
    FixedOrthogonalConjugation.norm_coefficient]

theorem norm_native_covariant (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b : Fin 4) :
    ‖ConstructedCurvatureChartCovariant.covariant V hpositiveR hrR wR (rightSmooth G c o) hwR t a b‖=
      ‖ConstructedCurvatureChartCovariant.covariant U hpositiveL hrL wL (leftSmooth G c o) hwL t a b‖ := by
  rw [←rightCovariant_eq_native G c o hBR hwR u V hpositiveR hrR t a b,
    ←leftCovariant_eq_native G c o hBL hwL u U hpositiveL hrL t a b]
  exact norm_covariant G c o hBL hBR hwL hwR u U V hpositiveL hpositiveR hrL hrR t ht a b


theorem sum_norm_native_covariant_sq (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    (∑ a : Fin 4,∑ b : Fin 4,
      ‖ConstructedCurvatureChartCovariant.covariant V hpositiveR hrR wR (rightSmooth G c o) hwR t a b‖^2)=
    ∑ a : Fin 4,∑ b : Fin 4,
      ‖ConstructedCurvatureChartCovariant.covariant U hpositiveL hrL wL (leftSmooth G c o) hwL t a b‖^2 := by
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact congrArg (fun z : ℝ => z^2)
    (norm_native_covariant G c o hBL hBR hwL hwR u U V hpositiveL hpositiveR hrL hrR t ht a b)

end
end YangMillsUniqueness.Geometry.GeometricOpenCovariantCurvatureOverlap
