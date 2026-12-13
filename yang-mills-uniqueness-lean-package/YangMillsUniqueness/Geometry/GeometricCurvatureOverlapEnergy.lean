import YangMillsUniqueness.Geometry.GeometricTemporalCurvatureOverlap
import YangMillsUniqueness.Geometry.GeometricPhysicalConnectionOverlap
import YangMillsUniqueness.Analysis.ConstructedChartOverlapL4
import YangMillsUniqueness.Analysis.ConstructedCurvatureSmoothChart
import YangMillsUniqueness.Gauge.LpCurvatureOverlapEstimate

/-! Actual two-flow curvature transfer across one genuine bundle overlap.
The discrepancy is the SAME constructed L4 endpoint and the second
curvature uses its actual critical chart representative. Both Jacobian
factors and the native source curvature difference are retained. -/
namespace YangMillsUniqueness.Geometry.GeometricCurvatureOverlapEnergy
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Components
variable {rank : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure X)
def componentL (a b : Fin 4) : TensorFiber rank →L[ℝ] MatrixFiber rank :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) b).comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) a)
def component {p : ℝ≥0∞} [Fact (1≤p)] (a b : Fin 4) (F : Lp (TensorFiber rank) p μ) :
    Lp (MatrixFiber rank) p μ := (componentL a b).compLpL p μ F
theorem component_ae {p : ℝ≥0∞} [Fact (1≤p)] (a b : Fin 4) (F : Lp (TensorFiber rank) p μ) :
    component μ a b F =ᵐ[μ] fun x => F x a b :=
  (componentL a b).coeFn_compLpL F
theorem component_sub {p : ℝ≥0∞} [Fact (1≤p)] (a b : Fin 4) (F H : Lp (TensorFiber rank) p μ) :
    component μ a b (F-H)=component μ a b F-component μ a b H := map_sub _ _ _
theorem norm_tensor_sq (F : Lp (TensorFiber rank) 2 μ) :
    ‖F‖^2=∑ a : Fin 4,∑ b : Fin 4,‖component μ a b F‖^2 := by
  let Q := fun a : Fin 4 => HilbertArrayLp.assemble μ 2 (fun b : Fin 4 => component μ a b F)
  have hrec : HilbertArrayLp.assemble μ 2 Q=F := by
    apply Lp.ext
    filter_upwards [HilbertArrayLp.assemble_ae μ 2 Q,
      ae_all_iff.mpr (fun a : Fin 4 => HilbertArrayLp.assemble_ae μ 2 (fun b : Fin 4 => component μ a b F)),
      ae_all_iff.mpr (fun a : Fin 4 => ae_all_iff.mpr (fun b : Fin 4 => component_ae μ a b F))]
      with x ho hi hc
    rw [ho]
    apply PiLp.ext
    intro a
    apply PiLp.ext
    intro b
    change Q a x b=F x a b
    rw [hi a]
    exact hc a b
  calc
    _ = ‖HilbertArrayLp.assemble μ 2 Q‖^2 := congrArg (fun Z => ‖Z‖^2) hrec.symm
    _ = ∑ a : Fin 4,‖Q a‖^2 := HilbertArrayLp.norm_assemble_two_sq μ Q
    _ = _ := Finset.sum_congr rfl (fun a _ => HilbertArrayLp.norm_assemble_two_sq μ _)
end Components

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {i j : Index G c} (o : GeometricTemporalCurvatureOverlap.Overlap G c i j)
  {bL bR : Domain} {rL rR : ℝ}
  (hBL : ball bL rL⊆(CompactBundleCover.patches i).U)
  (hBR : ball bR rR⊆(CompactBundleCover.patches j).U)
  (hwL : o.leftWindow.image⊆ball bL rL) (hwR : o.rightWindow.image⊆ball bR rR)
  {T : ℝ} {z : Initial G c} (u : Fin 2 → Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {PL : DiscreteRelativeGenerator.Node G bL rL} {PR : DiscreteRelativeGenerator.Node G bR rR}
  (U : ∀ k,GeometricBallTemporalCoulomb.Output G c i hBL (u k) hT PL)
  (V : ∀ k,GeometricBallTemporalCoulomb.Output G c j hBR (u k) hT PR)
local notation "μ" => domainMeasure o.U
local notation "wL" => BundleOverlapWeakH1.leftWindow2 o
local notation "wR" => BundleOverlapWeakH1.rightWindow2 o
local instance finite_overlap : IsFiniteMeasure (domainMeasure o.U) := o.leftWindow.source_finite

def centers : Fin 2 → Domain := ![bL,bR]
def radii : Fin 2 → ℝ := ![rL,rR]
def region : ConstructedChartOverlap.Region where
  windows := ![o.leftWindow,o.rightWindow]
  U := o.U
  open_patch := o.open_patch
  patch_subset := by intro k;fin_cases k <;> exact Subset.rfl

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
include hwL hwR in
theorem region_image (k : Fin 2) :
    ((region G c o).localWindow k).image⊆ball (centers (bL := bL) (bR := bR) k) (radii (rL := rL) (rR := rR) k) := by
  fin_cases k
  · exact hwL
  · exact hwR

def connections (k : Fin 2) : ∀ m : Fin 2,
    C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2
      (domainMeasure (ball (centers (bL := bL) (bR := bR) m) (radii (rL := rL) (rR := rR) m)))) :=
  Fin.cases (GeometricPhysicalBallPath.connectionPath G c i hBL (u k))
    (fun m => by have hm : m=0 := Subsingleton.elim _ _;subst m;exact GeometricPhysicalBallPath.connectionPath G c j hBR (u k))
def curvatures (k : Fin 2) : ∀ m : Fin 2,
    C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2
      (domainMeasure (ball (centers (bL := bL) (bR := bR) m) (radii (rL := rL) (rR := rR) m)))) :=
  Fin.cases (GeometricPhysicalBallPath.curvaturePath G c i hBL (u k))
    (fun m => by have hm : m=0 := Subsingleton.elim _ _;subst m;exact GeometricPhysicalBallPath.curvaturePath G c j hBR (u k))
def initialGauge : ∀ m : Fin 2,Lp (MatrixFiber rank) 2
    (domainMeasure (ball (centers (bL := bL) (bR := bR) m) (radii (rL := rL) (rR := rR) m))) :=
  Fin.cases PL.gauge.val (fun m => by have hm : m=0 := Subsingleton.elim _ _;subst m;exact PR.gauge.val)
def velocities (k : Fin 2) : ∀ m : Fin 2,
    Lp (Lp (CoefficientFiber rank) 2
      (domainMeasure (ball (centers (bL := bL) (bR := bR) m) (radii (rL := rL) (rR := rR) m))))
      2 (volume : Measure ℝ) :=
  Fin.cases (RestrictedWeakTimePrimitive.velocity (GeometricPhysicalBallPath.velocity_memLp G c i hBL (u k)))
    (fun m => by have hm : m=0 := Subsingleton.elim _ _;subst m;exact RestrictedWeakTimePrimitive.velocity (GeometricPhysicalBallPath.velocity_memLp G c j hBR (u k)))
def outputs : ∀ k m,ConstructedCoulombTemporal.Output G
    (centers (bL := bL) (bR := bR) m) (radii (rL := rL) (rR := rR) m) T
    (UniformSmoothCoulombBall.rho rank) hT (connections G c hBL hBR u k m)
    (curvatures G c hBL hBR u k m) (initialGauge (G := G) (PL := PL) (PR := PR) m)
    (velocities G c hBL hBR u k m) := fun k => Fin.cases (U k)
      (fun m => by have hm : m=0 := Subsingleton.elim _ _;subst m;exact V k)

def transition (y : Domain) : MatrixFiber rank :=
  o.U.indicator (GeometricTemporalCurvatureOverlap.principalTransition G c o) y
omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem transition_stronglyMeasurable : StronglyMeasurable (transition G c o) := by
  classical
  have hc : ContinuousOn (GeometricTemporalCurvatureOverlap.principalTransition G c o) o.U :=
    (GeometricPhysicalConnectionOverlap.transition_smooth G c o).continuousOn
  exact (hc.measurable_piecewise continuousOn_const o.open_patch.measurableSet).stronglyMeasurable
omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem transition_ae : transition G c o =ᵐ[μ] GeometricTemporalCurvatureOverlap.principalTransition G c o := by
  filter_upwards [ae_restrict_mem o.open_patch.measurableSet] with y hy
  exact indicator_of_mem hy _
omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem transition_mem : ∀ᵐ y ∂μ,transition G c o y∈G.carrier := by
  filter_upwards [transition_ae G c o,GeometricTemporalCurvatureOverlap.principalTransition_mem G c o] with y he hg
  rwa [he]

local notation "R" => region G c o
local notation "hR" => region_image G c o hwL hwR
local notation "O" => outputs G c hBL hBR u U V
local notation "K" => transition G c o
local notation "hmK" => transition_stronglyMeasurable G c o
local notation "hGK" => transition_mem G c o

def endpoint (t : Icc (0 : ℝ) T) : Lp (MatrixFiber rank) 4 μ :=
  ConstructedChartOverlapL4.endpoint R hR O K hmK hGK t
theorem endpoint_ae (t : Icc (0 : ℝ) T) : endpoint G c o hBL hBR hwL hwR u U V t =ᵐ[μ]
    ConstructedChartOverlap.discrepancy R O K t :=
  ConstructedChartOverlapL4.endpoint_ae R hR O K hmK hGK t

include hwL hwR in
theorem overlap_memLp (k : Fin 2) (t : Icc (0 : ℝ) T) :
    MemLp (ConstructedChartOverlap.overlap R O K k t) 2 μ := by
  have hm : StronglyMeasurable (ConstructedChartOverlap.overlap R O K k t) :=
    StronglyMeasurable.of_uncurry_left
      (ConstructedChartOverlap.overlap_joint R O K hmK k)
  apply MemLp.of_bound hm.aestronglyMeasurable ‖(1 : MatrixFiber rank)‖
  filter_upwards [ConstructedChartOverlap.ae_overlap_orthogonal R hR O K hGK k] with y hy
  exact (OrthogonalTarget.norm_eq_norm_one (hy t).1).le
def overlapClass (k : Fin 2) (t : Icc (0 : ℝ) T) : Lp (MatrixFiber rank) 2 μ :=
  (overlap_memLp G c o hBL hBR hwL hwR u U V k t).toLp _
theorem overlapClass_ae (k : Fin 2) (t : Icc (0 : ℝ) T) :
    overlapClass G c o hBL hBR hwL hwR u U V k t =ᵐ[μ] ConstructedChartOverlap.overlap R O K k t :=
  (overlap_memLp G c o hBL hBR hwL hwR u U V k t).coeFn_toLp
theorem overlapClass_geometric_ae (k : Fin 2) (t : Icc (0 : ℝ) T) :
    overlapClass G c o hBL hBR hwL hwR u U V k t =ᵐ[μ]
      GeometricTemporalCurvatureOverlap.overlap G c o hBL hBR (u k) (U k) (V k) t := by
  filter_upwards [overlapClass_ae G c o hBL hBR hwL hwR u U V k t,transition_ae G c o] with y he hk
  exact he.trans (congrArg (fun Q : MatrixFiber rank =>
    MatrixFiber.transpose (ConstructedGaugeChart.gauge o.leftWindow (U k) t y)*Q*
      ConstructedGaugeChart.gauge o.rightWindow (V k) t y) hk)
theorem overlapClass_orthogonal (k : Fin 2) (t : Icc (0 : ℝ) T) : ∀ᵐ y ∂μ,
    overlapClass G c o hBL hBR hwL hwR u U V k t y*
      MatrixFiber.transpose (overlapClass G c o hBL hBR hwL hwR u U V k t y)=1 := by
  filter_upwards [overlapClass_geometric_ae G c o hBL hBR hwL hwR u U V k t,
    GeometricTemporalCurvatureOverlap.overlap_orthogonal G c o hBL hBR hwL hwR (u k) (U k) (V k) t]
    with y he ho
  exact (congrArg (fun Q : MatrixFiber rank => Q*MatrixFiber.transpose Q) he).trans ho.1

def leftTensor (k : Fin 2) (t : Icc (0 : ℝ) T) : Lp (TensorFiber rank) 2 μ :=
  GeometricTemporalCurvatureOverlap.leftCurvature G c o hBL hwL (u k) (U k) t
def rightTensor (k : Fin 2) (t : Icc (0 : ℝ) T) : Lp (TensorFiber rank) 2 μ :=
  GeometricTemporalCurvatureOverlap.rightCurvature G c o hBR hwR (u k) (V k) t
def leftComponent (k : Fin 2) (t : Icc (0 : ℝ) T) (a b : Fin 4) : Lp (MatrixFiber rank) 2 μ :=
  component μ a b (leftTensor G c o hBL hwL u U k t)
def rightComponent (k : Fin 2) (t : Icc (0 : ℝ) T) (a b : Fin 4) : Lp (MatrixFiber rank) 2 μ :=
  component μ a b (rightTensor G c o hBR hwR u V k t)

theorem endpoint_negative_ae (t : Icc (0 : ℝ) T) :
    -endpoint G c o hBL hBR hwL hwR u U V t =ᵐ[μ] fun y =>
      overlapClass G c o hBL hBR hwL hwR u U V 1 t y-
        overlapClass G c o hBL hBR hwL hwR u U V 0 t y := by
  filter_upwards [Lp.coeFn_neg (endpoint G c o hBL hBR hwL hwR u U V t),
    endpoint_ae G c o hBL hBR hwL hwR u U V t,
    overlapClass_ae G c o hBL hBR hwL hwR u U V 0 t,
    overlapClass_ae G c o hBL hBR hwL hwR u U V 1 t] with y hn he h0 h1
  rw [hn]
  change -(endpoint G c o hBL hBR hwL hwR u U V t y)=_
  rw [he,h0,h1]
  change -(ConstructedChartOverlap.overlap R O K 0 t y-ConstructedChartOverlap.overlap R O K 1 t y)=_
  abel

theorem component_conjugate (hrL : 0<rL) (hrR : 0<rR)
    (k : Fin 2) (t : Icc (0 : ℝ) T) (a b : Fin 4) :
    rightComponent G c o hBR hwR u V k t a b=
      ContinuousCurvatureTransfer.curvatureL2 (overlapClass G c o hBL hBR hwL hwR u U V k t)
        (leftComponent G c o hBL hwL u U k t a b)
        (overlapClass_orthogonal G c o hBL hBR hwL hwR u U V k t) := by
  apply Lp.ext
  filter_upwards [component_ae μ a b (rightTensor G c o hBR hwR u V k t),
    component_ae μ a b (leftTensor G c o hBL hwL u U k t),
    overlapClass_geometric_ae G c o hBL hBR hwL hwR u U V k t,
    GeometricTemporalCurvatureOverlap.curvature_overlap_ae G c o hBL hBR hwL hwR
      (u k) (U k) (V k) hrL hrR t,
    ContinuousCurvatureTransfer.curvatureL2_ae (overlapClass G c o hBL hBR hwL hwR u U V k t)
      (leftComponent G c o hBL hwL u U k t a b)
      (overlapClass_orthogonal G c o hBL hBR hwL hwR u U V k t)] with y hr hl hQ hF hc
  change rightComponent G c o hBR hwR u V k t a b y=_ at hr
  change leftComponent G c o hBL hwL u U k t a b y=_ at hl
  exact hr.trans ((hF a b).trans (hc.trans (congrArg₂
    (fun Q F : MatrixFiber rank => MatrixFiber.transpose Q*F*Q) hQ hl)).symm)

set_option linter.defProp false in
def leftSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (BundleOverlapWeakH1.leftWindow2 o).chart
    (BundleOverlapWeakH1.leftWindow2 o).chart.source :=
  ((ManifoldSobolevChart.transition_smooth o.center (CompactBundleCover.centers i)).mono o.left_source).congr o.left_agrees

variable (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bL (GeometricPhysicalBallPath.connectionPath G c i hBL (u 1) t))
  (hrL : 0<rL)
def secondCritical (t : Icc (0 : ℝ) T) (a b : Fin 4) : Lp (MatrixFiber rank) 4 μ :=
  ConstructedCurvatureSmoothChart.critical (U 1) hpositive hrL wL (leftSmooth G c o) hwL t a b
theorem secondCritical_ae (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b : Fin 4) :
    secondCritical G c o hBL hwL u U hpositive hrL t a b =ᵐ[μ]
      leftComponent G c o hBL hwL u U 1 t a b := by
  have ht' : (t : ℝ)∈Ioc 0 T := ⟨ht,t.property.2⟩
  have he := ConstructedCurvatureSmoothChart.tensor_value_at (U 1) wL (leftSmooth G c o) hwL ht'
  have he' : SmoothChartTwoFormCompatibility.tensor o.U 2
      (ConstructedCurvatureSmoothChart.value (U 1) wL (leftSmooth G c o) hwL t)=
      leftTensor G c o hBL hwL u U 1 t := by
    change SmoothChartTwoFormCompatibility.tensor o.U 2
      (ConstructedCurvatureSmoothChart.value (U 1) wL (leftSmooth G c o) hwL t)=
      C2ChartOneForm.principalPull wL hwL ((U 1).node (projIcc 0 T hT.le (t : ℝ))).connection.curvature at he
    have htproj : projIcc 0 T hT.le (t : ℝ)=t := projIcc_of_mem hT.le t.property
    rw [htproj] at he
    exact he
  filter_upwards [ConstructedCurvatureSmoothChart.critical_compatible (U 1) hpositive hrL wL
      (leftSmooth G c o) hwL t a b,
    SmoothChartTwoFormCompatibility.tensor_ae o.U 2
      (ConstructedCurvatureSmoothChart.value (U 1) wL (leftSmooth G c o) hwL t),
    component_ae μ a b (leftTensor G c o hBL hwL u U 1 t)] with y hc htens hp
  change secondCritical G c o hBL hwL u U hpositive hrL t a b y=_ at hc
  have hv := congrArg (fun Z : Lp (TensorFiber rank) 2 μ => Z y a b) he'
  exact hc.trans ((htens a b).symm.trans (hv.trans hp.symm))

theorem component_energy_le (hrR : 0<rR) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (a b : Fin 4) :
    ‖rightComponent G c o hBR hwR u V 1 t a b-rightComponent G c o hBR hwR u V 0 t a b‖^2≤
      2*‖leftComponent G c o hBL hwL u U 1 t a b-leftComponent G c o hBL hwL u U 0 t a b‖^2+
      8*‖endpoint G c o hBL hBR hwL hwR u U V t‖^2*
        ‖secondCritical G c o hBL hwL u U hpositive hrL t a b‖^2 := by
  have he := LpCurvatureOverlapEstimate.norm_sq_curvature_difference_le
    (overlapClass G c o hBL hBR hwL hwR u U V 0 t) (overlapClass G c o hBL hBR hwL hwR u U V 1 t)
    (leftComponent G c o hBL hwL u U 0 t a b) (leftComponent G c o hBL hwL u U 1 t a b)
    (overlapClass_orthogonal G c o hBL hBR hwL hwR u U V 0 t)
    (overlapClass_orthogonal G c o hBL hBR hwL hwR u U V 1 t)
    (-endpoint G c o hBL hBR hwL hwR u U V t)
    (secondCritical G c o hBL hwL u U hpositive hrL t a b)
    (endpoint_negative_ae G c o hBL hBR hwL hwR u U V t)
    (secondCritical_ae G c o hBL hwL u U hpositive hrL t ht a b)
  rw [←component_conjugate G c o hBL hBR hwL hwR u U V hrL hrR 1 t a b,
    ←component_conjugate G c o hBL hBR hwL hwR u U V hrL hrR 0 t a b,norm_neg] at he
  exact he

def secondCriticalEnergy (t : Icc (0 : ℝ) T) : ℝ :=
  ∑ a : Fin 4,∑ b : Fin 4,‖secondCritical G c o hBL hwL u U hpositive hrL t a b‖^2

theorem tensor_energy_le (hrR : 0<rR) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ‖rightTensor G c o hBR hwR u V 1 t-rightTensor G c o hBR hwR u V 0 t‖^2≤
      2*‖leftTensor G c o hBL hwL u U 1 t-leftTensor G c o hBL hwL u U 0 t‖^2+
      8*‖endpoint G c o hBL hBR hwL hwR u U V t‖^2*
        secondCriticalEnergy G c o hBL hwL u U hpositive hrL t := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun b _ =>
      component_energy_le G c o hBL hBR hwL hwR u U V hpositive hrL hrR t ht a b))
  rw [norm_tensor_sq μ,norm_tensor_sq μ]
  simpa only [component_sub,leftComponent,rightComponent,secondCriticalEnergy,
    Finset.sum_add_distrib,←Finset.mul_sum] using hs

def nativeLeftDifference (t : Icc (0 : ℝ) T) : Lp (TensorFiber rank) 2 (domainMeasure (ball bL rL)) :=
  ((U 1).node t).connection.curvature-((U 0).node t).connection.curvature
def leftPullNorm : ℝ := ‖C2ChartOneForm.principalPull (rank := rank) wL hwL‖
theorem norm_left_difference_le (t : Icc (0 : ℝ) T) :
    ‖leftTensor G c o hBL hwL u U 1 t-leftTensor G c o hBL hwL u U 0 t‖≤
      leftPullNorm G c o hwL*‖nativeLeftDifference G c hBL u U t‖ := by
  change ‖C2ChartOneForm.principalPull wL hwL (((U 1).node t).connection.curvature)-
    C2ChartOneForm.principalPull wL hwL (((U 0).node t).connection.curvature)‖≤_
  rw [←map_sub]
  exact (C2ChartOneForm.principalPull wL hwL).le_opNorm _

theorem native_energy_le (hrR : 0<rR) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ‖rightTensor G c o hBR hwR u V 1 t-rightTensor G c o hBR hwR u V 0 t‖^2≤
      2*(leftPullNorm G c o hwL)^2*‖nativeLeftDifference G c hBL u U t‖^2+
      8*‖endpoint G c o hBL hBR hwL hwR u U V t‖^2*
        secondCriticalEnergy G c o hBL hwL u U hpositive hrL t := by
  have he := tensor_energy_le G c o hBL hBR hwL hwR u U V hpositive hrL hrR t ht
  have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_left_difference_le G c o hBL hwL u U t) 2
  rw [mul_pow] at hn
  exact he.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hn (by norm_num)) _).trans_eq (by ring))

end
end YangMillsUniqueness.Geometry.GeometricCurvatureOverlapEnergy
