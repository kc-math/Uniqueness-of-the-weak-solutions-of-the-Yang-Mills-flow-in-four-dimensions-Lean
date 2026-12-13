import YangMillsUniqueness.Geometry.GeometricPointDataRelativeDerivativeDissipation
import YangMillsUniqueness.Geometry.GeometricNativeCurvatureCoveredEnergy
import YangMillsUniqueness.Geometry.GeometricRelativeDerivativeImageCoercivity

/-! SAME selected supported native relative-derivative pieces are
recovered from the actual weighted common derivative minus BOTH Hessian
lower terms. The full native cover retains the literal curvature error. -/
namespace YangMillsUniqueness.Geometry.GeometricNativeRelativeDerivativePiece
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
local notation "hpU" => GeometricPointDataRelativeDerivativeDissipation.positiveU G c u v hT cap D orbitU orbitV
local notation "hpV" => GeometricPointDataRelativeDerivativeDissipation.positiveV G c u v hT cap D orbitU orbitV
local notation "difference" => ConstructedGeneratorDifferenceFields.curvatureDifference D.pair.left D.pair.right
local notation "intersection" => GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV D
local notation "piece" => GeometricSelectedNativeCutoffCover.nativePiece G c u v hT cap hcap orbitU orbitV D

def nativeDerivative (t : ℝ) : Lp (C2ThreeTensorImageInverse.Fiber rank) 2
    (GeometricSelectedNativeCutoffCover.nativeMeasure G c u v hT cap D) :=
  ConstructedRelativeDerivativeImageInverse.nativeDerivative D.pair.left D.pair.right hpU hpV D.ball.positive t

variable (j : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)
  (hne : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV D j).Nonempty)
local notation "o" => GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV D j hne
local notation "wL" => GeometricNativeOverlapWindow.leftWindow G c u v hT cap hcap orbitU orbitV D j hne
local notation "wR" => GeometricNativeOverlapWindow.rightWindow G c u v hT cap hcap orbitU orbitV D j hne
local notation "hwR" => GeometricNativeOverlapWindow.right_image_subset G c u v hT cap hcap orbitU orbitV D j hne
local notation "hμ" => GeometricNativeOverlapWindow.targetMeasure_le G c u v hT cap hcap orbitU orbitV D j hne
local notation "sR" => GeometricOpenCovariantCurvatureOverlap.rightSmooth G c o
local notation "χ" => GeometricFiniteTemporalCutoffCover.PointData.cutoff G c (selected j)
local notation "Mχ" => GeometricNativeDerivativeCutoffImageTransfer.multiply wL χ
local notation "CW" => GeometricNativeDerivativeCutoffImageTransfer.commonWeighted G c u v hT cap hcap orbitU orbitV D j hne

def weightedRight (t : ℝ) : Lp (C2ThreeTensorImageInverse.Fiber rank) 2 (wR).sourceMeasure :=
  Mχ (ConstructedRelativeDerivativeImageInverse.commonDerivative D.pair.left D.pair.right hpU hpV D.ball.positive wR sR hwR t)

def weightedLower (t : ℝ) : Lp (C2ThreeTensorImageInverse.Fiber rank) 2 (wR).sourceMeasure :=
  Mχ (ConstructedRelativeDerivativeImageInverse.hessianCurvature D.pair.left D.pair.right wR hwR t)

theorem commonWeighted_eq_sub (t : ℝ) :
    CW (nativeDerivative G c u v hT cap orbitU orbitV D t)=
      weightedRight G c u v hT cap hcap orbitU orbitV D j hne t-
        weightedLower G c u v hT cap hcap orbitU orbitV D j hne t := by
  have hd := ConstructedRelativeDerivativeImageInverse.common_eq_principal_add_hessian D.pair.left D.pair.right
    hpU hpV D.ball.positive wR sR hwR t
  have he : C2ThreeTensorImageInverse.principalPull wR hμ (nativeDerivative G c u v hT cap orbitU orbitV D t)=
      ConstructedRelativeDerivativeImageInverse.commonDerivative D.pair.left D.pair.right hpU hpV D.ball.positive wR sR hwR t-
        ConstructedRelativeDerivativeImageInverse.hessianCurvature D.pair.left D.pair.right wR hwR t := by
    rw [hd]
    abel
  change Mχ (C2ThreeTensorImageInverse.principalPull wR hμ (nativeDerivative G c u v hT cap orbitU orbitV D t))=_
  rw [he,map_sub]
  rfl

theorem norm_weightedLower_le {t : ℝ} (ht : t∈Ioc 0 T) :
    ‖weightedLower G c u v hT cap hcap orbitU orbitV D j hne t‖≤
      C2ThreeTensorDerivativeTransport.lowerBound (rank := rank) wR*‖difference t‖ := by
  have hm := GeometricNativeDerivativeCutoffImageTransfer.norm_multiply_le wL χ
    (ConstructedRelativeDerivativeImageInverse.hessianCurvature D.pair.left D.pair.right wR hwR t)
  have hp := C2ThreeTensorDerivativeTransport.norm_lowerPull_le wR hμ
    (ConstructedRelativeDerivativeImageInverse.nativeCurvature D.pair.left D.pair.right t)
  have he := ConstructedRelativeDerivativeImageInverse.nativeCurvature_at D.pair.left D.pair.right ht
  exact (hm.trans hp).trans_eq
    (congrArg (fun F => C2ThreeTensorDerivativeTransport.lowerBound (rank := rank) wR*‖F‖) he)

def leadingConstant : ℝ := 2*(C2ThreeTensorImageInverse.imageBound (rank := rank) wR)^2

def lowerConstant : ℝ := leadingConstant G c u v hT cap hcap orbitU orbitV D j hne*
  (C2ThreeTensorDerivativeTransport.lowerBound (rank := rank) wR)^2

theorem leadingConstant_nonneg : 0≤leadingConstant G c u v hT cap hcap orbitU orbitV D j hne := by
  unfold leadingConstant
  positivity

theorem lowerConstant_nonneg : 0≤lowerConstant G c u v hT cap hcap orbitU orbitV D j hne :=
  mul_nonneg (leadingConstant_nonneg G c u v hT cap hcap orbitU orbitV D j hne) (sq_nonneg _)

theorem piece_energy_le (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ‖piece j (nativeDerivative G c u v hT cap orbitU orbitV D t)‖^2≤
      leadingConstant G c u v hT cap hcap orbitU orbitV D j hne*
        ‖weightedRight G c u v hT cap hcap orbitU orbitV D j hne t‖^2+
      lowerConstant G c u v hT cap hcap orbitU orbitV D j hne*‖difference t‖^2 := by
  have hn := GeometricNativeDerivativeCutoffImageTransfer.norm_piece_sq_le_commonWeighted G c u v hT cap hcap
    orbitU orbitV D j hne (nativeDerivative G c u v hT cap orbitU orbitV D t)
  rw [commonWeighted_eq_sub G c u v hT cap hcap orbitU orbitV D j hne t] at hn
  have hs := norm_sub_le (weightedRight G c u v hT cap hcap orbitU orbitV D j hne t)
    (weightedLower G c u v hT cap hcap orbitU orbitV D j hne t)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hs 2
  have htwo : (‖weightedRight G c u v hT cap hcap orbitU orbitV D j hne t‖+
      ‖weightedLower G c u v hT cap hcap orbitU orbitV D j hne t‖)^2≤
      2*‖weightedRight G c u v hT cap hcap orbitU orbitV D j hne t‖^2+
      2*‖weightedLower G c u v hT cap hcap orbitU orbitV D j hne t‖^2 := by
    nlinarith [sq_nonneg (‖weightedRight G c u v hT cap hcap orbitU orbitV D j hne t‖-
      ‖weightedLower G c u v hT cap hcap orbitU orbitV D j hne t‖)]
  have hL := pow_le_pow_left₀ (norm_nonneg _)
    (norm_weightedLower_le G c u v hT cap hcap orbitU orbitV D j hne (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩)) 2
  rw [mul_pow] at hL
  have hb := (hsq.trans htwo).trans (add_le_add_right (mul_le_mul_of_nonneg_left hL (by norm_num)) _)
  exact hn.trans ((mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq
    (by dsimp only [leadingConstant,lowerConstant];ring))

/-- The SAME full original-ball curvature lower term is controlled by
its actual supported VALUE cover, not by a single overlap. -/
theorem piece_energy_le_selected_value (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ‖piece j (nativeDerivative G c u v hT cap orbitU orbitV D t)‖^2≤
      leadingConstant G c u v hT cap hcap orbitU orbitV D j hne*
        ‖weightedRight G c u v hT cap hcap orbitU orbitV D j hne t‖^2+
      lowerConstant G c u v hT cap hcap orbitU orbitV D j hne*
        (GeometricNativeCurvatureCoveredEnergy.constant G c u v hT cap hcap orbitU orbitV D*
          GeometricFiniteHodgeEnergy.selectedEnergy G c u v hT cap orbitU orbitV hcap t+
          GeometricNativeCurvatureCoveredEnergy.error G c u v hT cap hcap orbitU orbitV D t) :=
  (piece_energy_le G c u v hT cap hcap orbitU orbitV D j hne t ht).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (GeometricNativeCurvatureCoveredEnergy.native_energy_le_selected G c u v hT cap hcap orbitU orbitV D t ht)
      (lowerConstant_nonneg G c u v hT cap hcap orbitU orbitV D j hne)) _)

def pieceLeadingEnergy (t : ℝ) : ℝ := if h : (intersection j).Nonempty then
  leadingConstant G c u v hT cap hcap orbitU orbitV D j h*
    ‖weightedRight G c u v hT cap hcap orbitU orbitV D j h t‖^2 else 0

def pieceLower : ℝ := if h : (intersection j).Nonempty then
  lowerConstant G c u v hT cap hcap orbitU orbitV D j h else 0

theorem pieceLower_nonneg : 0≤pieceLower G c u v hT cap hcap orbitU orbitV D j := by
  by_cases h : (intersection j).Nonempty
  · rw [pieceLower,dite_eq_left h]
    exact lowerConstant_nonneg G c u v hT cap hcap orbitU orbitV D j h
  · rw [pieceLower,dite_eq_right h]

theorem piece_energy_le_branched (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ‖piece j (nativeDerivative G c u v hT cap orbitU orbitV D t)‖^2≤
      pieceLeadingEnergy G c u v hT cap hcap orbitU orbitV D j t+
        pieceLower G c u v hT cap hcap orbitU orbitV D j*‖difference t‖^2 := by
  by_cases h : (intersection j).Nonempty
  · rw [pieceLeadingEnergy,pieceLower,dite_eq_left h,dite_eq_left h]
    exact piece_energy_le G c u v hT cap hcap orbitU orbitV D j h t ht
  · rw [GeometricNativeOverlapWindow.nativePiece_eq_zero_of_empty G c u v hT cap hcap orbitU orbitV D j h,
      pieceLeadingEnergy,pieceLower,dite_eq_right h,dite_eq_right h,norm_zero,zero_pow (by decide : 2≠0),zero_mul,zero_add]

def leadingEnergy (t : ℝ) : ℝ := ∑ k : J,pieceLeadingEnergy G c u v hT cap hcap orbitU orbitV D k t

def lowerTotal : ℝ := ∑ k : J,pieceLower G c u v hT cap hcap orbitU orbitV D k

theorem lowerTotal_nonneg : 0≤lowerTotal G c u v hT cap hcap orbitU orbitV D :=
  Finset.sum_nonneg (fun k _=>pieceLower_nonneg G c u v hT cap hcap orbitU orbitV D k)

/-- Genuine coefficient-ONE SAME native cover gives the FULL original
relative derivative bound, retaining the exact weighted common fields. -/
theorem native_energy_le (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ‖nativeDerivative G c u v hT cap orbitU orbitV D t‖^2≤
      leadingEnergy G c u v hT cap hcap orbitU orbitV D t+
        lowerTotal G c u v hT cap hcap orbitU orbitV D*‖difference t‖^2 := by
  have hc := GeometricSelectedNativeCutoffCover.norm_sq_le_sum_nativePiece G c u v hT cap hcap orbitU orbitV D
    (nativeDerivative G c u v hT cap orbitU orbitV D t)
  have hs := Finset.sum_le_sum (fun k (_ : k∈(Finset.univ : Finset J))=>
    piece_energy_le_branched G c u v hT cap hcap orbitU orbitV D k t ht)
  exact hc.trans (hs.trans_eq (by rw [Finset.sum_add_distrib,←Finset.sum_mul];rfl))

theorem native_energy_le_selected_value (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ‖nativeDerivative G c u v hT cap orbitU orbitV D t‖^2≤
      leadingEnergy G c u v hT cap hcap orbitU orbitV D t+
      lowerTotal G c u v hT cap hcap orbitU orbitV D*
        (GeometricNativeCurvatureCoveredEnergy.constant G c u v hT cap hcap orbitU orbitV D*
          GeometricFiniteHodgeEnergy.selectedEnergy G c u v hT cap orbitU orbitV hcap t+
          GeometricNativeCurvatureCoveredEnergy.error G c u v hT cap hcap orbitU orbitV D t) :=
  (native_energy_le G c u v hT cap hcap orbitU orbitV D t ht).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (GeometricNativeCurvatureCoveredEnergy.native_energy_le_selected G c u v hT cap hcap orbitU orbitV D t ht)
      (lowerTotal_nonneg G c u v hT cap hcap orbitU orbitV D)) _)

def lowerError (t : ℝ) : ℝ := lowerTotal G c u v hT cap hcap orbitU orbitV D*
  GeometricNativeCurvatureCoveredEnergy.error G c u v hT cap hcap orbitU orbitV D t

theorem lowerError_integrable {τ t : ℝ} (hτ : τ∈Icc 0 T) (ht : t∈Icc 0 τ) :
    IntegrableOn (lowerError G c u v hT cap hcap orbitU orbitV D) (Icc 0 t) volume :=
  (GeometricNativeCurvatureCoveredEnergy.error_integrable G c u v hT cap hcap orbitU orbitV D hτ ht).const_mul _

end
end YangMillsUniqueness.Geometry.GeometricNativeRelativeDerivativePiece
