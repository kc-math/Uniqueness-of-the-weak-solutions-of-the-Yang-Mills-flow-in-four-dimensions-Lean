import YangMillsUniqueness.Geometry.GeometricSelectedConnectionFeedback
import YangMillsUniqueness.Geometry.GeometricSelectedGeneratorFeedback

/-! Genuine causal native value feedback on the SAME selected family.
Both external connection and generator weights retain history at the
current time; every actual coefficient has derived strict-prefix L1. -/
namespace YangMillsUniqueness.Geometry.GeometricSelectedNativeCausalFeedback
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

private theorem causal_value_bound {t iw cc E P C H : ℝ}
    (ht : 0≤t) (hiw : 0 ≤ iw) (hcc : 0≤cc) (hE : E≤8*t*P) (hP : P≤C*H) :
    iw*(8*(cc*E))≤(64*iw*C*(t*cc))*H := by
  calc
    _=(iw*8*cc)*E := by ring
    _≤(iw*8*cc)*(8*t*(C*H)) :=
      mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_left hP (mul_nonneg (by norm_num) ht)))
        (mul_nonneg (mul_nonneg hiw (by norm_num)) hcc)
    _=_ := by ring

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (cap : Index G c→ℝ) (hcap : ∀ i,0<cap i)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)

local notation "J" => GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV
local notation "selected" => GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV
local notation "Gsum" => GeometricFiniteHodgeEnergy.selectedGradientSum G c u v hT cap orbitU orbitV hcap
local notation "flow" => GeometricSelectedCompactOverlap.flow G c u v
local notation "OF" => GeometricPointDataWeightedEnergy.orbits G c u v orbitU orbitV

def history (t : ℝ) : ℝ := ∫ s in Icc 0 t,Gsum s

theorem history_continuousOn : ContinuousOn (history G c u v hT cap hcap orbitU orbitV) (Icc 0 T) :=
  intervalIntegral.continuousOn_primitive_Icc
    (GeometricSelectedOverlapGeneratorSource.gradientSum_integrable G c u v hT cap hcap orbitU orbitV)

section Pair
variable (a b : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)
  (hne : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV
    (GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV a) b).Nonempty)
local notation "o" => GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV (selected a) b hne
local notation "hwL" => GeometricNativeOverlapWindow.left_image_subset G c u v hT cap hcap orbitU orbitV (selected a) b hne
local notation "hwR" => GeometricNativeOverlapWindow.right_image_subset G c u v hT cap hcap orbitU orbitV (selected a) b hne
local notation "UL" => GeometricPointDataWeightedEnergy.outputs G c u v hT cap (selected b)
local notation "UR" => GeometricPointDataWeightedEnergy.outputs G c u v hT cap (selected a)

private theorem endpointEnergy_le_source {t : ℝ} (ht : t∈Icc 0 T) :
    GeometricOpenOverlapTime.endpointEnergy G c o (selected b).ball.inside (selected a).ball.inside
      hwL hwR flow UL UR t≤8*t*(∫ s in Icc 0 t,
        GeometricSelectedOverlapGeneratorSource.source G c u v hT cap hcap orbitU orbitV a b hne s) :=
  ConstructedChartOverlapEndpointTime.energy_le_source
    (GeometricCurvatureOverlapEnergy.region G c o)
    (GeometricCurvatureOverlapEnergy.region_image G c o hwL hwR)
    (GeometricCurvatureOverlapEnergy.outputs G c (selected b).ball.inside (selected a).ball.inside flow UL UR)
    (GeometricCurvatureOverlapEnergy.transition G c o)
    (GeometricCurvatureOverlapEnergy.transition_stronglyMeasurable G c o)
    (GeometricCurvatureOverlapEnergy.transition_mem G c o) ht
end Pair

variable (a : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)

namespace Connection
variable (iX : Index G c) {bX : Domain} {rX : ℝ}
  (hBX : ball bX rX⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) iX).U)
  {PX : DiscreteRelativeGenerator.Node G bX rX}
  (OX : GeometricBallTemporalCoulomb.Output G c iX hBX v hT PX)
  (hrX : 0<rX) (wX : C2ChartCoefficients.Window2)
  (hSmoothX : ContDiffOn ℝ (⊤ : ℕ∞) wX.chart wX.chart.source) (hwX : wX.toWindow.image⊆ball bX rX)

def pieceCoefficient (b : J) (t : ℝ) : ℝ := if h : (GeometricSelectedNativeCutoffCover.physicalIntersection
    G c u v hT cap hcap orbitU orbitV (selected a) b).Nonempty then
  GeometricSelectedConnectionFeedback.factor G c u v hT cap hcap orbitU orbitV a b h*
    GeometricSelectedConnectionFeedback.density G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX b h t else 0

def coefficient (t : ℝ) : ℝ := ∑ b : J,pieceCoefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX b t

theorem pieceCoefficient_nonneg (b : J) {t : ℝ} (ht : 0≤t) :
    0≤pieceCoefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX b t := by
  by_cases h : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV (selected a) b).Nonempty
  · rw [pieceCoefficient,dite_eq_left h]
    exact mul_nonneg (GeometricSelectedConnectionFeedback.factor_nonneg G c u v hT cap hcap orbitU orbitV a b h)
      (GeometricSelectedConnectionFeedback.density_nonneg G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX b h ht)
  · rw [pieceCoefficient,dite_eq_right h]

theorem coefficient_nonneg {t : ℝ} (ht : 0≤t) :
    0≤coefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX t :=
  Finset.sum_nonneg (fun b _=>pieceCoefficient_nonneg G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX b ht)

theorem weightedPieceError_le_causal (b : J) {t : ℝ} (ht : t∈Icc 0 T) :
    GeometricNativeConnectionFeedback.weightedPieceError G c u v hT cap hcap orbitU orbitV (selected a) iX hBX OX hrX wX hSmoothX hwX b t≤
      pieceCoefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX b t*
        history G c u v hT cap hcap orbitU orbitV t := by
  by_cases h : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV (selected a) b).Nonempty
  · let o := GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV (selected a) b h
    let hwL := GeometricNativeOverlapWindow.left_image_subset G c u v hT cap hcap orbitU orbitV (selected a) b h
    let hwR := GeometricNativeOverlapWindow.right_image_subset G c u v hT cap hcap orbitU orbitV (selected a) b h
    let UL := GeometricPointDataWeightedEnergy.outputs G c u v hT cap (selected b)
    let UR := GeometricPointDataWeightedEnergy.outputs G c u v hT cap (selected a)
    rw [pieceCoefficient,dite_eq_left h,GeometricNativeConnectionFeedback.weightedPieceError_eq G c u v hT cap hcap orbitU orbitV (selected a) iX hBX OX hrX wX hSmoothX hwX b h t]
    have he := GeometricCoupledValueErrorTime.coupledValueError_eq G c o (selected b).ball.inside (selected a).ball.inside
      hwL hwR flow UL UR OF (selected b).ball.positive iX hBX OX hrX wX hSmoothX hwX t
    change GeometricNativeConnectionFeedback.overlapError G c u v hT cap hcap orbitU orbitV (selected a) iX hBX OX hrX wX hSmoothX hwX b h t=_ at he
    rw [he]
    exact causal_value_bound ht.1
      (GeometricNativeCurvatureCoveredEnergy.inverseWeight_nonneg G c u v hT cap hcap orbitU orbitV (selected a) b h)
      (GeometricCoupledValueErrorTime.coupledCoefficient_nonneg G c o (selected b).ball.inside hwL flow UL OF
        (selected b).ball.positive iX hBX OX hrX wX hSmoothX hwX t)
      (endpointEnergy_le_source G c u v hT cap hcap orbitU orbitV a b h ht)
      (GeometricSelectedOverlapGeneratorSource.source_integral_le G c u v hT cap hcap orbitU orbitV a b h ht)
  · simp only [pieceCoefficient,GeometricNativeConnectionFeedback.weightedPieceError,GeometricNativeCurvatureCoveredEnergy.pieceError,
      dite_eq_right h,mul_zero,zero_mul,le_refl]

theorem weightedError_le_causal {t : ℝ} (ht : t∈Icc 0 T) :
    GeometricNativeConnectionFeedback.weightedError G c u v hT cap hcap orbitU orbitV (selected a) iX hBX OX hrX wX hSmoothX hwX t≤
      coefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX t*
        history G c u v hT cap hcap orbitU orbitV t := by
  rw [GeometricNativeConnectionFeedback.weightedError_eq_sum,coefficient,Finset.sum_mul]
  exact Finset.sum_le_sum (fun b _=>weightedPieceError_le_causal G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX b ht)

theorem weighted_nativeEnergy_le_causal {t : ℝ} (ht : t∈Icc 0 T) :
    GeometricNativeConnectionFeedback.coefficient G c u v hT orbitU orbitV iX hBX OX hrX wX hSmoothX hwX t*
      GeometricNativeCurvatureCoveredTime.nativeEnergy G c u v hT cap (selected a) t≤
      GeometricNativeCurvatureCoveredEnergy.constant G c u v hT cap hcap orbitU orbitV (selected a)*
        (GeometricNativeConnectionFeedback.coefficient G c u v hT orbitU orbitV iX hBX OX hrX wX hSmoothX hwX t*
          GeometricFiniteHodgeEnergy.selectedEnergy G c u v hT cap orbitU orbitV hcap t)+
      coefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX t*
        history G c u v hT cap hcap orbitU orbitV t :=
  (GeometricNativeConnectionFeedback.weighted_nativeEnergy_le G c u v hT cap hcap orbitU orbitV (selected a) iX hBX OX hrX wX hSmoothX hwX ht).trans
    (add_le_add_right (weightedError_le_causal G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX ht) _)

variable (hJoint : UniformParentJointSourceRealization.Joint G c u v orbitU orbitV)

include hJoint in
theorem pieceCoefficient_integrable (b : J) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (pieceCoefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX b) (Icc 0 τ) volume := by
  by_cases h : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV (selected a) b).Nonempty
  · have he : pieceCoefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX b=
        fun t=>GeometricSelectedConnectionFeedback.factor G c u v hT cap hcap orbitU orbitV a b h*
          GeometricSelectedConnectionFeedback.density G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX b h t := by
      funext t
      exact dite_eq_left h
    rw [he]
    exact (GeometricSelectedConnectionFeedback.density_integrable G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX b h hJoint hτ0 hτT).const_mul _
  · have he : pieceCoefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX b=(fun _ : ℝ=>0) := by
      funext t
      exact dite_eq_right h
    rw [he]
    exact integrable_zero _ _ _

include hJoint in
theorem coefficient_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (coefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX) (Icc 0 τ) volume :=
  integrable_finsetSum Finset.univ (fun b _=>pieceCoefficient_integrable G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX hJoint b hτ0 hτT)

include hJoint in
theorem causalProduct_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t=>coefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX t*
      history G c u v hT cap hcap orbitU orbitV t) (Icc 0 τ) volume :=
  (coefficient_integrable G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX hJoint hτ0 hτT).mul_continuousOn
    ((history_continuousOn G c u v hT cap hcap orbitU orbitV).mono (Icc_subset_Icc_right hτT.le)) isCompact_Icc

include hJoint in
theorem weightedError_integral_le_causal {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    (∫ s in Icc 0 t,GeometricNativeConnectionFeedback.weightedError G c u v hT cap hcap orbitU orbitV (selected a) iX hBX OX hrX wX hSmoothX hwX s)≤
      ∫ s in Icc 0 t,coefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX s*
        history G c u v hT cap hcap orbitU orbitV s :=
  integral_mono_ae
    (GeometricNativeConnectionFeedback.weightedError_integrable G c u v hT cap hcap orbitU orbitV (selected a) iX hBX OX hrX wX hSmoothX hwX hJoint hτ0 hτT ht)
    ((causalProduct_integrable G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX hJoint hτ0 hτT).mono_set
      (Icc_subset_Icc_right ht.2))
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs=>weightedError_le_causal G c u v hT cap hcap orbitU orbitV a iX hBX OX hrX wX hSmoothX hwX
      (t := s) ⟨hs.1,hs.2.trans (ht.2.trans hτT.le)⟩)
end Connection

namespace Generator
variable (iX : Index G c) {bX : Domain} {rX : ℝ}
  (hBX : ball bX rX⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) iX).U)
  {PX : DiscreteRelativeGenerator.Node G bX rX}
  (OX : GeometricBallTemporalCoulomb.Output G c iX hBX v hT PX)

def pieceCoefficient (b : J) (t : ℝ) : ℝ := if h : (GeometricSelectedNativeCutoffCover.physicalIntersection
    G c u v hT cap hcap orbitU orbitV (selected a) b).Nonempty then
  GeometricSelectedGeneratorFeedback.factor G c u v hT cap hcap orbitU orbitV a b h*
    GeometricSelectedGeneratorFeedback.density G c u v hT cap hcap orbitU orbitV a iX hBX OX  b h t else 0

def coefficient (t : ℝ) : ℝ := ∑ b : J,pieceCoefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX  b t

theorem pieceCoefficient_nonneg (b : J) {t : ℝ} (ht : 0≤t) :
    0≤pieceCoefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX  b t := by
  by_cases h : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV (selected a) b).Nonempty
  · rw [pieceCoefficient,dite_eq_left h]
    exact mul_nonneg (GeometricSelectedGeneratorFeedback.factor_nonneg G c u v hT cap hcap orbitU orbitV a b h)
      (GeometricSelectedGeneratorFeedback.density_nonneg G c u v hT cap hcap orbitU orbitV a iX hBX OX  b h ht)
  · rw [pieceCoefficient,dite_eq_right h]

theorem coefficient_nonneg {t : ℝ} (ht : 0≤t) :
    0≤coefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX  t :=
  Finset.sum_nonneg (fun b _=>pieceCoefficient_nonneg G c u v hT cap hcap orbitU orbitV a iX hBX OX  b ht)

theorem weightedPieceError_le_causal (b : J) {t : ℝ} (ht : t∈Icc 0 T) :
    GeometricNativeGeneratorFeedback.weightedPieceError G c u v hT cap hcap orbitU orbitV (selected a) iX hBX OX  b t≤
      pieceCoefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX  b t*
        history G c u v hT cap hcap orbitU orbitV t := by
  by_cases h : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV (selected a) b).Nonempty
  · let o := GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV (selected a) b h
    let hwL := GeometricNativeOverlapWindow.left_image_subset G c u v hT cap hcap orbitU orbitV (selected a) b h
    let hwR := GeometricNativeOverlapWindow.right_image_subset G c u v hT cap hcap orbitU orbitV (selected a) b h
    let UL := GeometricPointDataWeightedEnergy.outputs G c u v hT cap (selected b)
    let UR := GeometricPointDataWeightedEnergy.outputs G c u v hT cap (selected a)
    rw [pieceCoefficient,dite_eq_left h,GeometricNativeGeneratorFeedback.weightedPieceError_eq G c u v hT cap hcap orbitU orbitV (selected a) iX hBX OX  b h t]
    have he := GeometricGeneratorValueErrorTime.coupledValueError_eq G c o (selected b).ball.inside (selected a).ball.inside
      hwL hwR flow UL UR OF (selected b).ball.positive iX hBX OX  t
    change GeometricNativeGeneratorFeedback.overlapError G c u v hT cap hcap orbitU orbitV (selected a) iX hBX OX  b h t=_ at he
    rw [he]
    exact causal_value_bound ht.1
      (GeometricNativeCurvatureCoveredEnergy.inverseWeight_nonneg G c u v hT cap hcap orbitU orbitV (selected a) b h)
      (GeometricGeneratorValueErrorTime.coupledCoefficient_nonneg G c o (selected b).ball.inside hwL flow UL OF
        (selected b).ball.positive iX hBX OX  t)
      (endpointEnergy_le_source G c u v hT cap hcap orbitU orbitV a b h ht)
      (GeometricSelectedOverlapGeneratorSource.source_integral_le G c u v hT cap hcap orbitU orbitV a b h ht)
  · simp only [pieceCoefficient,GeometricNativeGeneratorFeedback.weightedPieceError,GeometricNativeCurvatureCoveredEnergy.pieceError,
      dite_eq_right h,mul_zero,zero_mul,le_refl]

theorem weightedError_le_causal {t : ℝ} (ht : t∈Icc 0 T) :
    GeometricNativeGeneratorFeedback.weightedError G c u v hT cap hcap orbitU orbitV (selected a) iX hBX OX  t≤
      coefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX  t*
        history G c u v hT cap hcap orbitU orbitV t := by
  rw [GeometricNativeGeneratorFeedback.weightedError_eq_sum,coefficient,Finset.sum_mul]
  exact Finset.sum_le_sum (fun b _=>weightedPieceError_le_causal G c u v hT cap hcap orbitU orbitV a iX hBX OX  b ht)

theorem weighted_nativeEnergy_le_causal {t : ℝ} (ht : t∈Icc 0 T) :
    GeometricNativeGeneratorFeedback.coefficient G c v hT  iX hBX OX  t*
      GeometricNativeCurvatureCoveredTime.nativeEnergy G c u v hT cap (selected a) t≤
      GeometricNativeCurvatureCoveredEnergy.constant G c u v hT cap hcap orbitU orbitV (selected a)*
        (GeometricNativeGeneratorFeedback.coefficient G c v hT  iX hBX OX  t*
          GeometricFiniteHodgeEnergy.selectedEnergy G c u v hT cap orbitU orbitV hcap t)+
      coefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX  t*
        history G c u v hT cap hcap orbitU orbitV t :=
  (GeometricNativeGeneratorFeedback.weighted_nativeEnergy_le G c u v hT cap hcap orbitU orbitV (selected a) iX hBX OX  ht).trans
    (add_le_add_right (weightedError_le_causal G c u v hT cap hcap orbitU orbitV a iX hBX OX  ht) _)

variable (hJoint : UniformParentJointSourceRealization.Joint G c u v orbitU orbitV)

include hJoint in
theorem pieceCoefficient_integrable (b : J) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (pieceCoefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX  b) (Icc 0 τ) volume := by
  by_cases h : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV (selected a) b).Nonempty
  · have he : pieceCoefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX  b=
        fun t=>GeometricSelectedGeneratorFeedback.factor G c u v hT cap hcap orbitU orbitV a b h*
          GeometricSelectedGeneratorFeedback.density G c u v hT cap hcap orbitU orbitV a iX hBX OX  b h t := by
      funext t
      exact dite_eq_left h
    rw [he]
    exact (GeometricSelectedGeneratorFeedback.density_integrable G c u v hT cap hcap orbitU orbitV a iX hBX OX  b h hJoint hτ0 hτT).const_mul _
  · have he : pieceCoefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX  b=(fun _ : ℝ=>0) := by
      funext t
      exact dite_eq_right h
    rw [he]
    exact integrable_zero _ _ _

include hJoint in
theorem coefficient_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (coefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX ) (Icc 0 τ) volume :=
  integrable_finsetSum Finset.univ (fun b _=>pieceCoefficient_integrable G c u v hT cap hcap orbitU orbitV a iX hBX OX  hJoint b hτ0 hτT)

include hJoint in
theorem causalProduct_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t=>coefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX  t*
      history G c u v hT cap hcap orbitU orbitV t) (Icc 0 τ) volume :=
  (coefficient_integrable G c u v hT cap hcap orbitU orbitV a iX hBX OX  hJoint hτ0 hτT).mul_continuousOn
    ((history_continuousOn G c u v hT cap hcap orbitU orbitV).mono (Icc_subset_Icc_right hτT.le)) isCompact_Icc

include hJoint in
theorem weightedError_integral_le_causal {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    (∫ s in Icc 0 t,GeometricNativeGeneratorFeedback.weightedError G c u v hT cap hcap orbitU orbitV (selected a) iX hBX OX  s)≤
      ∫ s in Icc 0 t,coefficient G c u v hT cap hcap orbitU orbitV a iX hBX OX  s*
        history G c u v hT cap hcap orbitU orbitV s :=
  integral_mono_ae
    (GeometricNativeGeneratorFeedback.weightedError_integrable G c u v hT cap hcap orbitU orbitV (selected a) iX hBX OX  hJoint hτ0 hτT ht)
    ((causalProduct_integrable G c u v hT cap hcap orbitU orbitV a iX hBX OX  hJoint hτ0 hτT).mono_set
      (Icc_subset_Icc_right ht.2))
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs=>weightedError_le_causal G c u v hT cap hcap orbitU orbitV a iX hBX OX 
      (t := s) ⟨hs.1,hs.2.trans (ht.2.trans hτT.le)⟩)
end Generator

end
end YangMillsUniqueness.Geometry.GeometricSelectedNativeCausalFeedback
