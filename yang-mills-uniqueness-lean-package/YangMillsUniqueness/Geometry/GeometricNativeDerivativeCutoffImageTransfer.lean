import YangMillsUniqueness.Geometry.GeometricNativeOverlapWindow
import YangMillsUniqueness.Spatial.C2ThreeTensorImageInverse
import YangMillsUniqueness.Spatial.LpSupportRestriction

/-! The SAME full native THREE-slot cutoff class is recovered on the exact
whole-overlap image. Slots retain curvature, curvature, derivative order. -/
namespace YangMillsUniqueness.Geometry.GeometricNativeDerivativeCutoffImageTransfer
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

def scalarField (x : Domain) : C2ThreeTensorImageInverse.Fiber rank→L[ℝ] C2ThreeTensorImageInverse.Fiber rank :=
  χ (w.chart x) • ContinuousLinearMap.id ℝ (C2ThreeTensorImageInverse.Fiber rank)

theorem scalarField_continuousOn : ContinuousOn (scalarField (rank := rank) w χ) w.chart.source :=
  (χ.continuous.continuousOn.comp w.chart.continuousOn (fun _ _=>mem_univ _)).smul continuousOn_const

def multiply : Lp (C2ThreeTensorImageInverse.Fiber rank) 2 w.sourceMeasure→L[ℝ]
    Lp (C2ThreeTensorImageInverse.Fiber rank) 2 w.sourceMeasure :=
  CompactChartOperator.multiplyL w.toWindow (scalarField w χ) (scalarField_continuousOn w χ) 2

theorem multiply_ae (F : Lp (C2ThreeTensorImageInverse.Fiber rank) 2 w.sourceMeasure) :
    multiply w χ F=ᵐ[w.sourceMeasure] fun x=>χ (w.chart x) • F x :=
  CompactChartOperator.multiply_ae w.toWindow (scalarField w χ) (scalarField_continuousOn w χ) 2 F

theorem norm_multiply_le (F : Lp (C2ThreeTensorImageInverse.Fiber rank) 2 w.sourceMeasure) :
    ‖multiply w χ F‖≤‖F‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [multiply_ae w χ F] with x hx
  rw [hx,norm_smul,Real.norm_of_nonneg χ.nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
end Scalar

section WeightedImage
variable {rank : ℕ} (w : C2ChartCoefficients.Window2)
  (f : Lp (C2ThreeTensorImageInverse.Fiber rank) 2 w.sourceMeasure)
  (ψ : Domain→ℝ) (F : Domain→C2ThreeTensorImageInverse.Fiber rank)
  (hv : f=ᵐ[w.sourceMeasure] fun x=>ψ x • C2ThreeTensorImageInverse.principalField w x
    (F (NonlinearChartMeasure.point w.chart x)))

include hv in
theorem imagePush_weighted_ae :
    C2ThreeTensorImageInverse.imagePush w f=ᵐ[w.toWindow.targetMeasure] fun y=>
      ψ (NonlinearChartMeasure.point w.chart.symm y) • F y := by
  have hi : C2ThreeTensorImageInverse.inverseMultiply w f=ᵐ[w.sourceMeasure] fun x=>
      ψ x • F (NonlinearChartMeasure.point w.chart x) := by
    filter_upwards [CompactChartOperator.multiply_ae w.toWindow (C2ThreeTensorImageInverse.inverseField w)
        (C2ThreeTensorImageInverse.inverseField_continuousOn w) 2 f,
      hv,ae_restrict_mem w.open_patch.measurableSet] with x hi hf hx
    change C2ThreeTensorImageInverse.inverseMultiply w f x=C2ThreeTensorImageInverse.inverseField w x (f x) at hi
    rw [hi,hf,map_smul,C2ThreeTensorImageInverse.inverseField_principal w (w.toWindow.patch_source hx)]
  filter_upwards [NonlinearChartLp.push_ae w.toWindow 2 (C2ThreeTensorImageInverse.inverseMultiply w f),
    w.toWindow.quasi_inverse.ae hi,ae_restrict_mem w.toWindow.image_open.measurableSet] with y hp hi hy
  exact hp.trans (hi.trans (congrArg (fun z=>ψ (NonlinearChartMeasure.point w.chart.symm y) • F z)
    (w.toWindow.point_right_inv hy)))
end WeightedImage

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {T : ℝ} {z : Initial G c}
  (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (cap : Index G c → ℝ) (hcap : ∀ i,0<cap i)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
  {q : M} (D : GeometricFiniteTemporalCutoffCover.PointData G c u v hT cap q)
  (j : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)
  (hne : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV D j).Nonempty)

local notation "selected" => GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV
local notation "wL" => GeometricNativeOverlapWindow.leftWindow G c u v hT cap hcap orbitU orbitV D j hne
local notation "wR" => GeometricNativeOverlapWindow.rightWindow G c u v hT cap hcap orbitU orbitV D j hne
local notation "hμ" => GeometricNativeOverlapWindow.targetMeasure_le G c u v hT cap hcap orbitU orbitV D j hne
local notation "μ" => GeometricSelectedNativeCutoffCover.nativeMeasure G c u v hT cap D
local notation "χ" => GeometricFiniteTemporalCutoffCover.PointData.cutoff G c (selected j)
local notation "piece" => GeometricSelectedNativeCutoffCover.nativePiece G c u v hT cap hcap orbitU orbitV D j
local notation "weight" => GeometricNativeOverlapWindow.weight G c u v hT cap hcap orbitU orbitV D j hne

def commonWeighted : Lp (C2ThreeTensorImageInverse.Fiber rank) 2 μ→L[ℝ] Lp (C2ThreeTensorImageInverse.Fiber rank) 2 (wR).sourceMeasure :=
  (multiply wL χ).comp
    (C2ThreeTensorImageInverse.principalPull wR hμ)

theorem commonWeighted_ae (F : Lp (C2ThreeTensorImageInverse.Fiber rank) 2 μ) :
    commonWeighted G c u v hT cap hcap orbitU orbitV D j hne F =ᵐ[(wR).sourceMeasure]
      fun x => weight x • C2ThreeTensorImageInverse.principalField wR x
        (F (NonlinearChartMeasure.point (wR).chart x)) := by
  filter_upwards [multiply_ae wL χ
      (C2ThreeTensorImageInverse.principalPull wR hμ F),
    CompactChartOperator.pullL_ae (wR).toWindow (C2ThreeTensorImageInverse.principalField wR)
      (C2ThreeTensorImageInverse.principalField_continuousOn wR) hμ 2 (by norm_num) F] with x hs hp
  change commonWeighted G c u v hT cap hcap orbitU orbitV D j hne F x=
    χ ((wL).chart x) • C2ThreeTensorImageInverse.principalPull wR hμ F x at hs
  change C2ThreeTensorImageInverse.principalPull wR hμ F x=C2ThreeTensorImageInverse.principalField wR x
    (F (NonlinearChartMeasure.point (wR).chart x)) at hp
  rw [hs,hp]
  rfl

theorem imagePush_eq_restriction (F : Lp (C2ThreeTensorImageInverse.Fiber rank) 2 μ) :
    C2ThreeTensorImageInverse.imagePush wR (commonWeighted G c u v hT cap hcap orbitU orbitV D j hne F)=
      NonlinearChartRestriction.restrictL hμ 2 (piece F) := by
  apply Lp.ext
  filter_upwards [imagePush_weighted_ae wR
      (commonWeighted G c u v hT cap hcap orbitU orbitV D j hne F) weight F
      (commonWeighted_ae G c u v hT cap hcap orbitU orbitV D j hne F),
    NonlinearChartRestriction.restrictL_ae hμ 2 (piece F),
    ae_mono hμ (GeometricSelectedNativeCutoffCover.nativePiece_ae G c u v hT cap hcap orbitU orbitV D j F),
    ae_restrict_mem (wR).toWindow.image_open.measurableSet] with y hp hr hs hy
  rw [hp,hr,hs]
  have he := GeometricNativeOverlapWindow.weight_inverse G c u v hT cap hcap orbitU orbitV D j hne hy
  change weight (NonlinearChartMeasure.point (wR).chart.symm y)=
    GeometricSelectedNativeCutoffCover.scalar G c u v hT cap hcap orbitU orbitV D j y at he
  rw [he]

theorem norm_piece_eq_imagePush (F : Lp (C2ThreeTensorImageInverse.Fiber rank) 2 μ) :
    ‖piece F‖=‖C2ThreeTensorImageInverse.imagePush wR
      (commonWeighted G c u v hT cap hcap orbitU orbitV D j hne F)‖ := by
  have he := LpSupportRestriction.norm_restrict_eq
    (GeometricNativeOverlapWindow.right_image_subset G c u v hT cap hcap orbitU orbitV D j hne)
    (wR).toWindow.image_open.measurableSet 2 (piece F)
    (GeometricNativeOverlapWindow.nativePiece_vanishes_off_image G c u v hT cap hcap orbitU orbitV D j hne F)
  change ‖NonlinearChartRestriction.restrictL hμ 2 (piece F)‖=‖piece F‖ at he
  rw [imagePush_eq_restriction G c u v hT cap hcap orbitU orbitV D j hne F]
  exact he.symm

theorem norm_piece_le_commonWeighted (F : Lp (C2ThreeTensorImageInverse.Fiber rank) 2 μ) :
    ‖piece F‖≤C2ThreeTensorImageInverse.imageBound (rank := rank) wR*
      ‖commonWeighted G c u v hT cap hcap orbitU orbitV D j hne F‖ := by
  rw [norm_piece_eq_imagePush G c u v hT cap hcap orbitU orbitV D j hne F]
  exact C2ThreeTensorImageInverse.norm_imagePush_le wR _

theorem norm_piece_sq_le_commonWeighted (F : Lp (C2ThreeTensorImageInverse.Fiber rank) 2 μ) :
    ‖piece F‖^2≤(C2ThreeTensorImageInverse.imageBound (rank := rank) wR)^2*
      ‖commonWeighted G c u v hT cap hcap orbitU orbitV D j hne F‖^2 := by
  have h := norm_piece_le_commonWeighted G c u v hT cap hcap orbitU orbitV D j hne F
  calc
    _≤(C2ThreeTensorImageInverse.imageBound (rank := rank) wR*
        ‖commonWeighted G c u v hT cap hcap orbitU orbitV D j hne F‖)^2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (C2ThreeTensorImageInverse.imageBound_nonneg wR) (norm_nonneg _))).mpr h
    _=_ := mul_pow _ _ 2

end
end YangMillsUniqueness.Geometry.GeometricNativeDerivativeCutoffImageTransfer
