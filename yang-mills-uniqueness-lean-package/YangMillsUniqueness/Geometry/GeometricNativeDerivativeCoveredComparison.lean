import YangMillsUniqueness.Geometry.GeometricWeightedRelativeDerivativeAssembly

/-! Actual finite native derivative comparison. The selected LEFT cutoff is
retained through the forward physical bound, weighted middle comparison and
supported RIGHT inverse. Both Hessian and all three overlap errors remain. -/
namespace YangMillsUniqueness.Geometry.GeometricNativeDerivativeCoveredComparison
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators Classical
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
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (cap : Index G c→ℝ) (hcap : ∀ i,0<cap i)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
  {q : M} (D : GeometricFiniteTemporalCutoffCover.PointData G c u v hT cap q)
local notation "J" => GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV
local notation "selected" => GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV
local notation "flow" => GeometricSelectedCompactOverlap.flow G c u v
local notation "difference" => ConstructedGeneratorDifferenceFields.curvatureDifference D.pair.left D.pair.right
local notation "native" => GeometricNativeRelativeDerivativePiece.nativeDerivative G c u v hT cap orbitU orbitV D
local notation "intersection" => GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV D

/-- Actual forward physical bound on an arbitrary genuine PointData,
factored before selecting a dependent overlap window. -/
def pointDataBound (w : C2ChartCoefficients.Window2) (t : ℝ) : ℝ :=
  GeometricPointDataRelativeDerivativeDissipation.relativeConstant (rank := rank) w*
    (GeometricRelativeCutoffDissipation.dissipationConstant G c D.ball.index D.ball.inside
        u v D.pair.left D.pair.right D.datum*
        GeometricPointDataRelativeDerivativeDissipation.dissipation G c u v hT cap D t+
      GeometricRelativeCutoffDissipation.curvatureConstant G c D.ball.index D.ball.inside
        u v D.pair.left D.pair.right D.datum*
        GeometricLocalizedRelativeHodge.valueEnergy G c D.ball.index D.ball.inside
          u v D.pair.left D.pair.right D.datum t+
      GeometricRelativeCutoffDissipation.connectionConstant G c D.ball.index D.ball.inside
        u v D.pair.left D.pair.right D.datum*
        GeometricLocalizedHodgeTime.connectionCoefficient G c D.ball.index D.ball.inside
          u v D.pair.left D.pair.right D.datum
          (GeometricPointDataRelativeDerivativeDissipation.positiveV G c u v hT cap D orbitU orbitV)
          D.ball.positive t)+
    GeometricPointDataRelativeDerivativeDissipation.metricConstant G c u v hT cap D w*
      GeometricPointDataCurvatureCoercivity.energy G c u v hT cap D t

section Nonempty
variable (j : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)
  (hne : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV D j).Nonempty)
local notation "L" => selected j
local notation "iL" => GeometricFiniteTemporalCutoffCover.Ball.index
  (GeometricFiniteTemporalCutoffCover.PointData.ball L)
local notation "hBL" => GeometricFiniteTemporalCutoffCover.Ball.inside
  (GeometricFiniteTemporalCutoffCover.PointData.ball L)
local notation "hrL" => GeometricFiniteTemporalCutoffCover.Ball.positive
  (GeometricFiniteTemporalCutoffCover.PointData.ball L)
local notation "OL0" => GeometricFiniteTemporalCutoffCover.Pair.left
  (GeometricFiniteTemporalCutoffCover.PointData.pair L)
local notation "OL1" => GeometricFiniteTemporalCutoffCover.Pair.right
  (GeometricFiniteTemporalCutoffCover.PointData.pair L)
local notation "dL" => GeometricFiniteTemporalCutoffCover.PointData.datum L
local notation "o" => GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV D j hne
local notation "wL" => GeometricNativeOverlapWindow.leftWindow G c u v hT cap hcap orbitU orbitV D j hne
local notation "sL" => GeometricOpenCovariantCurvatureOverlap.leftSmooth G c o
local notation "hwL" => GeometricNativeOverlapWindow.left_image_subset G c u v hT cap hcap orbitU orbitV D j hne
local notation "hwR" => GeometricNativeOverlapWindow.right_image_subset G c u v hT cap hcap orbitU orbitV D j hne
local notation "UL" => GeometricPointDataWeightedEnergy.outputs G c u v hT cap L
local notation "UR" => GeometricPointDataWeightedEnergy.outputs G c u v hT cap D
local notation "hpL" => GeometricWeightedRelativeDerivativeAssembly.positive G c u v hT cap orbitU orbitV L
local notation "hpR" => GeometricWeightedRelativeDerivativeAssembly.positive G c u v hT cap orbitU orbitV D
local notation "hpV" => GeometricPointDataRelativeDerivativeDissipation.positiveV G c u v hT cap L orbitU orbitV
local notation "χ" => GeometricFiniteTemporalCutoffCover.PointData.cutoff G c L
local notation "leftEnergy" => GeometricPointDataRelativeDerivativeDissipation.weightedEnergy G c u v hT cap L
  orbitU orbitV wL sL hwL
local notation "right" => GeometricNativeRelativeDerivativePiece.weightedRight G c u v hT cap hcap orbitU orbitV D j hne
local notation "H" => GeometricOpenRelativeCurvatureOverlap.endpoint G c o hBL D.ball.inside hwL hwR flow UL UR
local notation "AL" => GeometricOpenRelativeCurvatureOverlap.leftConnection G c o hBL hwL flow UL
local notation "AR" => GeometricOpenRelativeCurvatureOverlap.rightConnection G c o D.ball.inside hwR flow UR
local notation "criticalDerivative" => GeometricOpenRelativeCurvatureOverlap.secondDerivativeCriticalEnergy G c o
  hBL hwL flow UL hpL hrL
local notation "criticalLeft" => GeometricOpenRelativeCurvatureOverlap.secondLeftCriticalEnergy G c o
  hBL hwL flow UL hpL hrL
local notation "criticalRight" => GeometricOpenRelativeCurvatureOverlap.secondRightCriticalEnergy G c o
  D.ball.inside hwR flow UR hpR D.ball.positive

/-- The genuine endpoint/higher-derivative and BOTH connection-curvature errors.
The zero branch is only outside the positive physical time interval. -/
def overlapError (t : ℝ) : ℝ := if ht : t∈Ioc 0 T then
  let s : Icc (0 : ℝ) T := ⟨t,ht.1.le,ht.2⟩
  16*‖H s‖^2*criticalDerivative s ht.1+
    16*‖AL 0 s-AL 1 s‖^2*criticalLeft s+
    16*‖AR 0 s-AR 1 s‖^2*criticalRight s
  else 0

theorem overlapError_at (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    overlapError G c u v hT cap hcap orbitU orbitV D j hne t=
      16*‖H t‖^2*criticalDerivative t ht+
        16*‖AL 0 t-AL 1 t‖^2*criticalLeft t+
        16*‖AR 0 t-AR 1 t‖^2*criticalRight t := by
  rw [overlapError,dite_eq_left (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩)]

/-- The SAME selected physical Dphi and all frozen forward lower terms. -/
def physicalBound (t : ℝ) : ℝ :=
  pointDataBound G c u v hT cap orbitU orbitV L wL t

theorem left_energy_le_physical_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    leftEnergy t≤physicalBound G c u v hT cap hcap orbitU orbitV D j hne t :=
  GeometricPointDataRelativeDerivativeDissipation.weighted_energy_le_dissipation_ae G c u v hT cap L orbitU orbitV
    wL sL hwL

theorem right_energy_le (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ‖right t‖^2≤4*leftEnergy t+overlapError G c u v hT cap hcap orbitU orbitV D j hne t := by
  have hleft : leftEnergy t=
      GeometricWeightedRelativeCurvatureOverlap.leftRelativeEnergy G c o hBL hwL flow UL hpL
        hrL χ t :=
    GeometricWeightedRelativeDerivativeAssembly.pointData_left_energy_eq G c u v hT cap orbitU orbitV L o hwL t
  rw [GeometricWeightedRelativeDerivativeAssembly.selected_right_energy_eq G c u v hT cap orbitU orbitV D hcap j hne t,
    hleft,overlapError_at G c u v hT cap hcap orbitU orbitV D j hne t ht]
  simpa only [add_assoc] using
    GeometricWeightedRelativeCurvatureOverlap.total_relative_energy_le G c o hBL D.ball.inside
      hwL hwR flow UL UR hpL hpR hrL D.ball.positive χ t ht

theorem right_energy_le_physical_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    ‖right t‖^2≤4*physicalBound G c u v hT cap hcap orbitU orbitV D j hne t+
      overlapError G c u v hT cap hcap orbitU orbitV D j hne t := by
  have htime : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),t∈Ioc (0 : ℝ) T := by
    rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [left_energy_le_physical_ae G c u v hT cap hcap orbitU orbitV D j hne,htime] with t hL ht
  exact (right_energy_le G c u v hT cap hcap orbitU orbitV D j hne ⟨t,ht.1.le,ht.2⟩ ht.1).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hL (by norm_num)) _)
end Nonempty

variable (j : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)

/-- Empty original physical intersections contribute literally zero. -/
def pieceBound (t : ℝ) : ℝ := if h : (intersection j).Nonempty then
  GeometricNativeRelativeDerivativePiece.leadingConstant G c u v hT cap hcap orbitU orbitV D j h*
    (4*physicalBound G c u v hT cap hcap orbitU orbitV D j h t+
      overlapError G c u v hT cap hcap orbitU orbitV D j h t)
  else 0

theorem pieceLeadingEnergy_le_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    GeometricNativeRelativeDerivativePiece.pieceLeadingEnergy G c u v hT cap hcap orbitU orbitV D j t≤
      pieceBound G c u v hT cap hcap orbitU orbitV D j t := by
  by_cases h : (intersection j).Nonempty
  · filter_upwards [right_energy_le_physical_ae G c u v hT cap hcap orbitU orbitV D j h] with t ht
    rw [GeometricNativeRelativeDerivativePiece.pieceLeadingEnergy,pieceBound,dite_eq_left h,dite_eq_left h]
    exact mul_le_mul_of_nonneg_left ht
      (GeometricNativeRelativeDerivativePiece.leadingConstant_nonneg G c u v hT cap hcap orbitU orbitV D j h)
  · filter_upwards [] with t
    simp only [GeometricNativeRelativeDerivativePiece.pieceLeadingEnergy,pieceBound,dite_eq_right h,le_refl]

def bound (t : ℝ) : ℝ := ∑ k : J,pieceBound G c u v hT cap hcap orbitU orbitV D k t

/-- The actual coefficient-ONE supported cover now controls the FULL native
relative derivative by SAME selected physical dissipation and every retained
overlap/Hessian/value lower term. No time-integrability premise or claim. -/
theorem native_energy_le_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    ‖native t‖^2≤bound G c u v hT cap hcap orbitU orbitV D t+
      GeometricNativeRelativeDerivativePiece.lowerTotal G c u v hT cap hcap orbitU orbitV D*‖difference t‖^2 := by
  have htime : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),t∈Ioc (0 : ℝ) T := by
    rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [ae_all_iff.mpr (fun k : J=>
    pieceLeadingEnergy_le_ae G c u v hT cap hcap orbitU orbitV D k),htime] with t hpiece ht
  have hsum := Finset.sum_le_sum (fun k (_ : k∈(Finset.univ : Finset J))=>hpiece k)
  exact (GeometricNativeRelativeDerivativePiece.native_energy_le G c u v hT cap hcap orbitU orbitV D
    ⟨t,ht.1.le,ht.2⟩ ht.1).trans (add_le_add_left hsum _)

end
end YangMillsUniqueness.Geometry.GeometricNativeDerivativeCoveredComparison
