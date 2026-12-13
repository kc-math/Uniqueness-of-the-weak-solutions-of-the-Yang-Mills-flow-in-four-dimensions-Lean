import YangMillsUniqueness.Geometry.GeometricNativeOverlapWindow
import YangMillsUniqueness.Spatial.C2TensorCutoffTransport
import YangMillsUniqueness.Spatial.C2TensorImagePush
import YangMillsUniqueness.Spatial.LpSupportRestriction

/-! The SAME full native cutoff class is recovered on the exact chart
image by actual inverse push. Its norm is genuinely the image norm. -/
namespace YangMillsUniqueness.Geometry.GeometricNativeCutoffImageTransfer
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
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

def commonWeighted : Lp (TensorFiber rank) 2 μ→L[ℝ] Lp (TensorFiber rank) 2 (wR).sourceMeasure :=
  (C2TensorCutoffTransport.sourceMultiply wL χ (χ).continuous).comp
    (C2TensorPullCoercivity.tensorPull wR hμ)

theorem commonWeighted_ae (F : Lp (TensorFiber rank) 2 μ) :
    commonWeighted G c u v hT cap hcap orbitU orbitV D j hne F =ᵐ[(wR).sourceMeasure]
      fun x => weight x • C2ChartCoefficients.principalField wR x
        (F (NonlinearChartMeasure.point (wR).chart x)) := by
  filter_upwards [C2TensorCutoffTransport.sourceMultiply_ae wL χ (χ).continuous
      (C2TensorPullCoercivity.tensorPull wR hμ F),
    CompactChartOperator.pullL_ae (wR).toWindow (C2ChartCoefficients.principalField wR)
      (C2ChartCoefficients.principalField_continuousOn wR) hμ 2 (by norm_num) F] with x hs hp
  change commonWeighted G c u v hT cap hcap orbitU orbitV D j hne F x=
    χ ((wL).chart x) • C2TensorPullCoercivity.tensorPull wR hμ F x at hs
  change C2TensorPullCoercivity.tensorPull wR hμ F x=C2ChartCoefficients.principalField wR x
    (F (NonlinearChartMeasure.point (wR).chart x)) at hp
  rw [hs,hp]
  rfl

theorem imagePush_eq_restriction (F : Lp (TensorFiber rank) 2 μ) :
    C2TensorImagePush.operator wR (commonWeighted G c u v hT cap hcap orbitU orbitV D j hne F)=
      NonlinearChartRestriction.restrictL hμ 2 (piece F) := by
  apply Lp.ext
  filter_upwards [C2TensorImagePush.operator_weighted_ae wR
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

theorem norm_piece_eq_imagePush (F : Lp (TensorFiber rank) 2 μ) :
    ‖piece F‖=‖C2TensorImagePush.operator wR
      (commonWeighted G c u v hT cap hcap orbitU orbitV D j hne F)‖ := by
  have he := LpSupportRestriction.norm_restrict_eq
    (GeometricNativeOverlapWindow.right_image_subset G c u v hT cap hcap orbitU orbitV D j hne)
    (wR).toWindow.image_open.measurableSet 2 (piece F)
    (GeometricNativeOverlapWindow.nativePiece_vanishes_off_image G c u v hT cap hcap orbitU orbitV D j hne F)
  change ‖NonlinearChartRestriction.restrictL hμ 2 (piece F)‖=‖piece F‖ at he
  rw [imagePush_eq_restriction G c u v hT cap hcap orbitU orbitV D j hne F]
  exact he.symm

theorem norm_piece_le_commonWeighted (F : Lp (TensorFiber rank) 2 μ) :
    ‖piece F‖≤C2TensorImagePush.bound (rank := rank) wR*
      ‖commonWeighted G c u v hT cap hcap orbitU orbitV D j hne F‖ := by
  rw [norm_piece_eq_imagePush G c u v hT cap hcap orbitU orbitV D j hne F]
  exact C2TensorImagePush.norm_operator_le wR _

theorem norm_piece_sq_le_commonWeighted (F : Lp (TensorFiber rank) 2 μ) :
    ‖piece F‖^2≤(C2TensorImagePush.bound (rank := rank) wR)^2*
      ‖commonWeighted G c u v hT cap hcap orbitU orbitV D j hne F‖^2 := by
  have h := norm_piece_le_commonWeighted G c u v hT cap hcap orbitU orbitV D j hne F
  calc
    _≤(C2TensorImagePush.bound (rank := rank) wR*
        ‖commonWeighted G c u v hT cap hcap orbitU orbitV D j hne F‖)^2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (C2TensorImagePush.bound_nonneg wR) (norm_nonneg _))).mpr h
    _=_ := mul_pow _ _ 2

end
end YangMillsUniqueness.Geometry.GeometricNativeCutoffImageTransfer
