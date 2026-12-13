import YangMillsUniqueness.Analysis.ConstructedRelativeDerivativeImageInverse
import YangMillsUniqueness.Geometry.GeometricOpenRelativeCurvatureOverlap

/-! Actual original-IMAGE relative-derivative coercivity for the SAME
whole-overlap fields and scalar relative energies. Both Hessian lower
terms are retained through the actual constructed lower operator. -/
namespace YangMillsUniqueness.Geometry.GeometricRelativeDerivativeImageCoercivity
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private theorem square_bound {z a b K L : ℝ} (hz : 0≤z) (hK : 0≤K)
    (ha : 0≤a) (hL : 0≤L) (hb : 0≤b) (h : z≤K*(a+L*b)) :
    z^2≤2*K^2*a^2+2*K^2*L^2*b^2 := by
  have hsq := (sq_le_sq₀ hz (mul_nonneg hK (add_nonneg ha (mul_nonneg hL hb)))).mpr h
  have hs : (a+L*b)^2≤2*a^2+2*(L*b)^2 := by nlinarith [sq_nonneg (a-L*b)]
  have hp := mul_le_mul_of_nonneg_left hs (sq_nonneg K)
  rw [mul_pow] at hsq
  exact hsq.trans (hp.trans_eq (by ring))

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
local notation "wL" => BundleOverlapWeakH1.leftWindow2 o
local notation "wR" => BundleOverlapWeakH1.rightWindow2 o
local notation "sL" => GeometricOpenCovariantCurvatureOverlap.leftSmooth G c o
local notation "sR" => GeometricOpenCovariantCurvatureOverlap.rightSmooth G c o
local notation "hmL" => NonlinearChartSobolev.image_measure_le
  (C2ChartCoefficients.Window2.toWindow (BundleOverlapWeakH1.leftWindow2 o)) hwL
local notation "hmR" => NonlinearChartSobolev.image_measure_le
  (C2ChartCoefficients.Window2.toWindow (BundleOverlapWeakH1.rightWindow2 o)) hwR

def leftNativeImage (t : Icc (0 : ℝ) T) :
    Lp (C2ThreeTensorImageInverse.Fiber rank) 2 (wL).toWindow.targetMeasure :=
  NonlinearChartRestriction.restrictL hmL 2
    (ConstructedRelativeDerivativeImageInverse.nativeDerivative (U 0) (U 1) (hpositiveL 0) (hpositiveL 1) hrL t)

def rightNativeImage (t : Icc (0 : ℝ) T) :
    Lp (C2ThreeTensorImageInverse.Fiber rank) 2 (wR).toWindow.targetMeasure :=
  NonlinearChartRestriction.restrictL hmR 2
    (ConstructedRelativeDerivativeImageInverse.nativeDerivative (V 0) (V 1) (hpositiveR 0) (hpositiveR 1) hrR t)

theorem common_left_energy_eq (t : Icc (0 : ℝ) T) :
    ‖ConstructedRelativeDerivativeImageInverse.commonDerivative (U 0) (U 1)
      (hpositiveL 0) (hpositiveL 1) hrL wL sL hwL t‖^2=
        GeometricOpenRelativeCurvatureOverlap.leftRelativeEnergy G c o hBL hwL u U hpositiveL hrL t := by
  change ‖C2ThreeTensorDerivativeTransport.assemble (wL).U
    (GeometricRelativeDerivativeNativeTransport.transport (U 0) (U 1)
      (hpositiveL 0) (hpositiveL 1) hrL wL sL hwL t)‖^2=_
  rw [C2ThreeTensorDerivativeTransport.norm_assemble_sq]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [←GeometricOpenRelativeCurvatureOverlap.left_eq_native_transport G c o hBL hwL u U hpositiveL hrL t a b]

theorem common_right_energy_eq (t : Icc (0 : ℝ) T) :
    ‖ConstructedRelativeDerivativeImageInverse.commonDerivative (V 0) (V 1)
      (hpositiveR 0) (hpositiveR 1) hrR wR sR hwR t‖^2=
        GeometricOpenRelativeCurvatureOverlap.rightRelativeEnergy G c o hBR hwR u V hpositiveR hrR t := by
  change ‖C2ThreeTensorDerivativeTransport.assemble (wR).U
    (GeometricRelativeDerivativeNativeTransport.transport (V 0) (V 1)
      (hpositiveR 0) (hpositiveR 1) hrR wR sR hwR t)‖^2=_
  rw [C2ThreeTensorDerivativeTransport.norm_assemble_sq]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [←GeometricOpenRelativeCurvatureOverlap.right_eq_native_transport G c o hBR hwR u V hpositiveR hrR t a b]

theorem left_image_energy_le (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ‖leftNativeImage G c o hBL hwL u U hpositiveL hrL t‖^2≤
      2*(C2ThreeTensorImageInverse.imageBound (rank := rank) wL)^2*
        GeometricOpenRelativeCurvatureOverlap.leftRelativeEnergy G c o hBL hwL u U hpositiveL hrL t+
      2*(C2ThreeTensorImageInverse.imageBound (rank := rank) wL)^2*
        (C2ThreeTensorDerivativeTransport.lowerBound (rank := rank) wL)^2*
          ‖ConstructedGeneratorDifferenceFields.curvatureDifference (U 0) (U 1) t‖^2 := by
  have hn := ConstructedRelativeDerivativeImageInverse.norm_native_image_le_nodeCurvature (U 0) (U 1)
    (hpositiveL 0) (hpositiveL 1) hrL wL sL hwL (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩)
  have hs := square_bound (norm_nonneg _) (C2ThreeTensorImageInverse.imageBound_nonneg (rank := rank) wL)
    (norm_nonneg _) (C2ThreeTensorDerivativeTransport.lowerBound_nonneg (rank := rank) wL) (norm_nonneg _) hn
  rw [common_left_energy_eq G c o hBL hwL u U hpositiveL hrL t] at hs
  exact hs

theorem right_image_energy_le (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ‖rightNativeImage G c o hBR hwR u V hpositiveR hrR t‖^2≤
      2*(C2ThreeTensorImageInverse.imageBound (rank := rank) wR)^2*
        GeometricOpenRelativeCurvatureOverlap.rightRelativeEnergy G c o hBR hwR u V hpositiveR hrR t+
      2*(C2ThreeTensorImageInverse.imageBound (rank := rank) wR)^2*
        (C2ThreeTensorDerivativeTransport.lowerBound (rank := rank) wR)^2*
          ‖ConstructedGeneratorDifferenceFields.curvatureDifference (V 0) (V 1) t‖^2 := by
  have hn := ConstructedRelativeDerivativeImageInverse.norm_native_image_le_nodeCurvature (V 0) (V 1)
    (hpositiveR 0) (hpositiveR 1) hrR wR sR hwR (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩)
  have hs := square_bound (norm_nonneg _) (C2ThreeTensorImageInverse.imageBound_nonneg (rank := rank) wR)
    (norm_nonneg _) (C2ThreeTensorDerivativeTransport.lowerBound_nonneg (rank := rank) wR) (norm_nonneg _) hn
  rw [common_right_energy_eq G c o hBR hwR u V hpositiveR hrR t] at hs
  exact hs

end
end YangMillsUniqueness.Geometry.GeometricRelativeDerivativeImageCoercivity
