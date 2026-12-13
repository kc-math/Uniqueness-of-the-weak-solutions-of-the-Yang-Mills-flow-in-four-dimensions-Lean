import YangMillsUniqueness.Geometry.GeometricNativeRelativeDerivativePiece
import YangMillsUniqueness.Geometry.GeometricWeightedRelativeCurvatureOverlap

/-! Exact SAME-scalar assembly of the actual relative derivative classes.
All 64 ordered components retain curvature, curvature, derivative slots. -/
namespace YangMillsUniqueness.Geometry.GeometricWeightedRelativeDerivativeAssembly
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

section Scalar
variable {rank : ℕ} (w : C2ChartCoefficients.Window2) {a : Domain} (χ : ContDiffBump a)
  (C : SmoothChartTwoFormH1.Gradients rank w.U)

theorem assemble_multiply :
    GeometricNativeDerivativeCutoffImageTransfer.multiply w χ (C2ThreeTensorDerivativeTransport.assemble w.U C)=
      C2ThreeTensorDerivativeTransport.assemble w.U
        (fun i k=>WeightedRelativeLpComparison.multiply w χ (C i k)) := by
  apply Lp.ext
  filter_upwards [GeometricNativeDerivativeCutoffImageTransfer.multiply_ae w χ
      (C2ThreeTensorDerivativeTransport.assemble w.U C),
    C2ThreeTensorDerivativeTransport.assemble_ae w.U C,
    C2ThreeTensorDerivativeTransport.assemble_ae w.U
      (fun i k=>WeightedRelativeLpComparison.multiply w χ (C i k)),
    ae_all_iff.mpr (fun i : Fin 4=>ae_all_iff.mpr (fun k : Fin 4=>
      WeightedRelativeLpComparison.multiply_ae w χ (C i k)))] with x hcut hC hA hc
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro k
  rw [hA i k,hc i k,hcut]
  exact congrArg (fun q : CoefficientFiber rank=>χ (w.chart x) • q) (hC i k)

theorem norm_assemble_multiply_sq :
    ‖GeometricNativeDerivativeCutoffImageTransfer.multiply w χ
      (C2ThreeTensorDerivativeTransport.assemble w.U C)‖^2=
      ∑ i : Fin 4,∑ k : Fin 4,‖WeightedRelativeLpComparison.multiply w χ (C i k)‖^2 := by
  rw [assemble_multiply w χ C,C2ThreeTensorDerivativeTransport.norm_assemble_sq]
end Scalar

section ActualOverlap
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
  {T : ℝ} {z : Initial G c} (u : Fin 2 → Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {PL : DiscreteRelativeGenerator.Node G bL rL} {PR : DiscreteRelativeGenerator.Node G bR rR}
  (U : ∀ k,GeometricBallTemporalCoulomb.Output G c i hBL (u k) hT PL)
  (V : ∀ k,GeometricBallTemporalCoulomb.Output G c j hBR (u k) hT PR)
  (hpositiveL : ∀ k,∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bL
      (GeometricPhysicalBallPath.connectionPath G c i hBL (u k) t))
  (hpositiveR : ∀ k,∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bR
      (GeometricPhysicalBallPath.connectionPath G c j hBR (u k) t))
  (hrL : 0<rL) (hrR : 0<rR)
  {aχ : Domain} (χ : ContDiffBump aχ)
local notation "wL" => BundleOverlapWeakH1.leftWindow2 o
local notation "wR" => BundleOverlapWeakH1.rightWindow2 o
local notation "sL" => GeometricOpenCovariantCurvatureOverlap.leftSmooth G c o
local notation "sR" => GeometricOpenCovariantCurvatureOverlap.rightSmooth G c o

theorem common_left_energy_eq (t : Icc (0 : ℝ) T) :
    ‖GeometricNativeDerivativeCutoffImageTransfer.multiply wL χ
      (ConstructedRelativeDerivativeImageInverse.commonDerivative (U 0) (U 1)
        (hpositiveL 0) (hpositiveL 1) hrL wL sL hwL t)‖^2=
      GeometricWeightedRelativeCurvatureOverlap.leftRelativeEnergy G c o hBL hwL u U hpositiveL hrL χ t := by
  apply (norm_assemble_multiply_sq wL χ
    (GeometricRelativeDerivativeNativeTransport.transport (U 0) (U 1)
      (hpositiveL 0) (hpositiveL 1) hrL wL sL hwL t)).trans
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [←GeometricOpenRelativeCurvatureOverlap.left_eq_native_transport G c o hBL hwL u U hpositiveL hrL t a b]
  rfl

theorem common_right_energy_eq (t : Icc (0 : ℝ) T) :
    ‖GeometricNativeDerivativeCutoffImageTransfer.multiply wL χ
      (ConstructedRelativeDerivativeImageInverse.commonDerivative (V 0) (V 1)
        (hpositiveR 0) (hpositiveR 1) hrR wR sR hwR t)‖^2=
      GeometricWeightedRelativeCurvatureOverlap.rightRelativeEnergy G c o hBR hwR u V hpositiveR hrR χ t := by
  apply (norm_assemble_multiply_sq wL χ
    (GeometricRelativeDerivativeNativeTransport.transport (V 0) (V 1)
      (hpositiveR 0) (hpositiveR 1) hrR wR sR hwR t)).trans
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [←GeometricOpenRelativeCurvatureOverlap.right_eq_native_transport G c o hBR hwR u V hpositiveR hrR t a b]
  rfl
end ActualOverlap

section PointData
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (cap : Index G c→ℝ)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
  {q : M} (D : GeometricFiniteTemporalCutoffCover.PointData G c u v hT cap q)
local notation "flow" => GeometricSelectedCompactOverlap.flow G c u v
local notation "UD" => GeometricPointDataWeightedEnergy.outputs G c u v hT cap D

set_option linter.defProp false in
def positive : ∀ k : Fin 2,∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G
      (chartAt Domain (CompactBundleCover.centers D.ball.index) q)
      (GeometricPhysicalBallPath.connectionPath G c D.ball.index D.ball.inside (flow k) t) :=
  Fin.cases (GeometricPointDataRelativeDerivativeDissipation.positiveU G c u v hT cap D orbitU orbitV)
    (fun m=>by
      have hm : m=0 := Subsingleton.elim _ _
      subst m
      exact GeometricPointDataRelativeDerivativeDissipation.positiveV G c u v hT cap D orbitU orbitV)
local notation "hpD" => positive G c u v hT cap orbitU orbitV D
local notation "χD" => GeometricFiniteTemporalCutoffCover.PointData.cutoff G c D

theorem pointData_left_energy_eq {j : Index G c} (o : GeometricTemporalCurvatureOverlap.Overlap G c D.ball.index j)
    (hw : o.leftWindow.image⊆ball (chartAt Domain (CompactBundleCover.centers D.ball.index) q) D.ball.radius)
    (t : Icc (0 : ℝ) T) :
    GeometricPointDataRelativeDerivativeDissipation.weightedEnergy G c u v hT cap D orbitU orbitV
      (BundleOverlapWeakH1.leftWindow2 o) (GeometricOpenCovariantCurvatureOverlap.leftSmooth G c o) hw t=
    GeometricWeightedRelativeCurvatureOverlap.leftRelativeEnergy G c o D.ball.inside hw flow UD hpD
      D.ball.positive χD t :=
  common_left_energy_eq G c o D.ball.inside hw flow UD hpD D.ball.positive χD t

variable (hcap : ∀ i,0<cap i)
  (j : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)
  (hne : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV D j).Nonempty)
local notation "o" => GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV D j hne
local notation "hwR" => GeometricNativeOverlapWindow.right_image_subset G c u v hT cap hcap orbitU orbitV D j hne
local notation "selected" => GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV
local notation "χL" => GeometricFiniteTemporalCutoffCover.PointData.cutoff G c (selected j)

theorem selected_right_energy_eq (t : Icc (0 : ℝ) T) :
    ‖GeometricNativeRelativeDerivativePiece.weightedRight G c u v hT cap hcap orbitU orbitV D j hne t‖^2=
      GeometricWeightedRelativeCurvatureOverlap.rightRelativeEnergy G c o D.ball.inside hwR flow UD hpD
        D.ball.positive χL t :=
  common_right_energy_eq G c o D.ball.inside hwR flow UD hpD D.ball.positive χL t
end PointData

end
end YangMillsUniqueness.Geometry.GeometricWeightedRelativeDerivativeAssembly
