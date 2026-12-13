import YangMillsUniqueness.Geometry.GeometricPointDataWeightedEnergy
import YangMillsUniqueness.Geometry.GeometricNativeCutoffImageTransfer

/-! Full native curvature differences are controlled by the SAME selected
metric energy and literal overlap errors. Each cutoff piece is pushed
from its genuine whole-overlap image; no small-image norm is substituted. -/
namespace YangMillsUniqueness.Geometry.GeometricNativeCurvatureCoveredEnergy
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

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
local notation "intersection" => GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV D
local notation "difference" => ConstructedGeneratorDifferenceFields.curvatureDifference D.pair.left D.pair.right
local notation "piece" => GeometricSelectedNativeCutoffCover.nativePiece G c u v hT cap hcap orbitU orbitV D

variable (j : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)
  (hne : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV D j).Nonempty)
local notation "o" => GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV D j hne
local notation "hwL" => GeometricNativeOverlapWindow.left_image_subset G c u v hT cap hcap orbitU orbitV D j hne
local notation "hwR" => GeometricNativeOverlapWindow.right_image_subset G c u v hT cap hcap orbitU orbitV D j hne
local notation "wR" => GeometricNativeOverlapWindow.rightWindow G c u v hT cap hcap orbitU orbitV D j hne

def inverseWeight : ℝ := (C2TensorImagePush.bound (rank := rank) wR)^2

theorem inverseWeight_nonneg : 0 ≤ inverseWeight G c u v hT cap hcap orbitU orbitV D j hne := sq_nonneg _

def overlapConstant : ℝ :=
  GeometricPointDataWeightedEnergy.comparisonConstant G c u v hT cap (selected j) D o hwL

def overlapError (t : ℝ) : ℝ :=
  GeometricPointDataWeightedEnergy.valueError G c u v hT cap (selected j) D o hwL hwR orbitU orbitV t

theorem commonWeighted_eq : GeometricNativeCutoffImageTransfer.commonWeighted G c u v hT cap hcap orbitU orbitV D j hne=
    GeometricPointDataWeightedEnergy.commonWeightedRight G c u v hT cap (selected j) D o hwR := rfl

theorem piece_energy_le (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ‖piece j (difference t)‖^2≤
      inverseWeight G c u v hT cap hcap orbitU orbitV D j hne*
        overlapConstant G c u v hT cap hcap orbitU orbitV D j hne*
          GeometricPointDataCurvatureCoercivity.energy G c u v hT cap (selected j) t+
      inverseWeight G c u v hT cap hcap orbitU orbitV D j hne*
        overlapError G c u v hT cap hcap orbitU orbitV D j hne t := by
  have hp := GeometricNativeCutoffImageTransfer.norm_piece_sq_le_commonWeighted G c u v hT cap hcap orbitU orbitV D j hne (difference t)
  have hc := GeometricPointDataWeightedEnergy.common_energy_le G c u v hT cap (selected j) D o hwL hwR orbitU orbitV t ht
  rw [←commonWeighted_eq G c u v hT cap hcap orbitU orbitV D j hne] at hc
  exact hp.trans ((mul_le_mul_of_nonneg_left hc (inverseWeight_nonneg G c u v hT cap hcap orbitU orbitV D j hne)).trans_eq
    (by dsimp only [inverseWeight,overlapConstant,overlapError];ring))

def pieceConstant : ℝ := if h : (intersection j).Nonempty then
  inverseWeight G c u v hT cap hcap orbitU orbitV D j h*
    overlapConstant G c u v hT cap hcap orbitU orbitV D j h else 0

def pieceError (t : ℝ) : ℝ := if h : (intersection j).Nonempty then
  inverseWeight G c u v hT cap hcap orbitU orbitV D j h*
    overlapError G c u v hT cap hcap orbitU orbitV D j h t else 0

theorem pieceConstant_nonneg : 0≤pieceConstant G c u v hT cap hcap orbitU orbitV D j := by
  by_cases h : (intersection j).Nonempty
  · rw [pieceConstant,dite_eq_left h]
    exact mul_nonneg (inverseWeight_nonneg G c u v hT cap hcap orbitU orbitV D j h)
      (GeometricPointDataWeightedEnergy.comparisonConstant_nonneg G c u v hT cap (selected j) D
        (GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV D j h)
        (GeometricNativeOverlapWindow.left_image_subset G c u v hT cap hcap orbitU orbitV D j h))
  · rw [pieceConstant,dite_eq_right h]

theorem pieceError_nonneg (t : ℝ) : 0≤pieceError G c u v hT cap hcap orbitU orbitV D j t := by
  by_cases h : (intersection j).Nonempty
  · rw [pieceError,dite_eq_left h]
    exact mul_nonneg (inverseWeight_nonneg G c u v hT cap hcap orbitU orbitV D j h)
      (GeometricPointDataWeightedEnergy.valueError_nonneg G c u v hT cap (selected j) D
        (GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV D j h)
        (GeometricNativeOverlapWindow.left_image_subset G c u v hT cap hcap orbitU orbitV D j h)
        (GeometricNativeOverlapWindow.right_image_subset G c u v hT cap hcap orbitU orbitV D j h) orbitU orbitV t)
  · rw [pieceError,dite_eq_right h]

theorem piece_energy_le_selected (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ‖piece j (difference t)‖^2≤pieceConstant G c u v hT cap hcap orbitU orbitV D j*
      GeometricFiniteHodgeEnergy.selectedEnergy G c u v hT cap orbitU orbitV hcap t+
        pieceError G c u v hT cap hcap orbitU orbitV D j t := by
  by_cases h : (intersection j).Nonempty
  · rw [pieceConstant,pieceError,dite_eq_left h,dite_eq_left h]
    have he := piece_energy_le G c u v hT cap hcap orbitU orbitV D j h t ht
    have hE := GeometricPointDataCurvatureCoercivity.energy_le_sum G c u v hT cap
      (Subtype.val : J→M) selected j t
    exact he.trans (add_le_add_left (mul_le_mul_of_nonneg_left hE
      (by simpa only [pieceConstant,dite_eq_left h] using pieceConstant_nonneg G c u v hT cap hcap orbitU orbitV D j)) _)
  · rw [GeometricNativeOverlapWindow.nativePiece_eq_zero_of_empty G c u v hT cap hcap orbitU orbitV D j h,
      pieceConstant,pieceError,dite_eq_right h,dite_eq_right h,norm_zero,zero_pow (by decide : 2≠0),zero_mul,zero_add]

def constant : ℝ := ∑ k : J,pieceConstant G c u v hT cap hcap orbitU orbitV D k

def error (t : ℝ) : ℝ := ∑ k : J,pieceError G c u v hT cap hcap orbitU orbitV D k t

theorem constant_nonneg : 0≤constant G c u v hT cap hcap orbitU orbitV D :=
  Finset.sum_nonneg (fun k _=>pieceConstant_nonneg G c u v hT cap hcap orbitU orbitV D k)

theorem error_nonneg (t : ℝ) : 0≤error G c u v hT cap hcap orbitU orbitV D t :=
  Finset.sum_nonneg (fun k _=>pieceError_nonneg G c u v hT cap hcap orbitU orbitV D k t)

theorem native_energy_le_selected (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ‖difference t‖^2≤constant G c u v hT cap hcap orbitU orbitV D*
      GeometricFiniteHodgeEnergy.selectedEnergy G c u v hT cap orbitU orbitV hcap t+
        error G c u v hT cap hcap orbitU orbitV D t := by
  have hp := GeometricSelectedNativeCutoffCover.curvatureDifference_norm_sq_le G c u v hT cap hcap orbitU orbitV D t
  have hs := Finset.sum_le_sum (fun k (_ : k∈(Finset.univ : Finset J))=>
    piece_energy_le_selected G c u v hT cap hcap orbitU orbitV D k t ht)
  exact hp.trans (hs.trans_eq (by rw [Finset.sum_add_distrib,←Finset.sum_mul];rfl))

theorem pieceError_integrable {τ t : ℝ} (hτ : τ∈Icc 0 T) (ht : t∈Icc 0 τ) :
    IntegrableOn (pieceError G c u v hT cap hcap orbitU orbitV D j) (Icc 0 t) volume := by
  by_cases h : (intersection j).Nonempty
  · have he : pieceError G c u v hT cap hcap orbitU orbitV D j=
        fun s=>inverseWeight G c u v hT cap hcap orbitU orbitV D j h*
          overlapError G c u v hT cap hcap orbitU orbitV D j h s := by
      funext s
      exact dite_eq_left h
    rw [he]
    exact (GeometricPointDataWeightedEnergy.valueError_integrable G c u v hT cap (selected j) D
      (GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV D j h)
      (GeometricNativeOverlapWindow.left_image_subset G c u v hT cap hcap orbitU orbitV D j h)
      (GeometricNativeOverlapWindow.right_image_subset G c u v hT cap hcap orbitU orbitV D j h)
      orbitU orbitV hτ ht).const_mul _
  · have he : pieceError G c u v hT cap hcap orbitU orbitV D j=(fun _ : ℝ=>0) := by
      funext s
      exact dite_eq_right h
    rw [he]
    exact integrable_zero _ _ _

theorem error_integrable {τ t : ℝ} (hτ : τ∈Icc 0 T) (ht : t∈Icc 0 τ) :
    IntegrableOn (error G c u v hT cap hcap orbitU orbitV D) (Icc 0 t) volume :=
  integrable_finsetSum Finset.univ (fun k _=>pieceError_integrable G c u v hT cap hcap orbitU orbitV D k hτ ht)

end
end YangMillsUniqueness.Geometry.GeometricNativeCurvatureCoveredEnergy
