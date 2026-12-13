import YangMillsUniqueness.Geometry.GeometricNativeDerivativeCoveredComparison
import YangMillsUniqueness.Geometry.GeometricSelectedNativeCausalFeedback
import YangMillsUniqueness.Geometry.GeometricSelectedDerivativeEndpointCausal
import YangMillsUniqueness.Geometry.GeometricOpenConnectionCurvatureErrors

/-! All three SAME selected derivative-overlap errors are bounded by
actual selected energy and CAUSAL generator history. Both connection
sides retain their genuine full-ball value cover. -/
namespace YangMillsUniqueness.Geometry.GeometricSelectedDerivativeOverlapCausal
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
local notation "flow" => GeometricSelectedCompactOverlap.flow G c u v
local notation "OF" => GeometricPointDataWeightedEnergy.orbits G c u v orbitU orbitV
local notation "E" => GeometricFiniteHodgeEnergy.selectedEnergy G c u v hT cap orbitU orbitV hcap
local notation "history" => GeometricSelectedNativeCausalFeedback.history G c u v hT cap hcap orbitU orbitV

section PointDataMatching
variable {qD : M} (D : GeometricFiniteTemporalCutoffCover.PointData G c u v hT cap qD)
local notation "hpD" => GeometricPointDataRelativeDerivativeDissipation.positiveV G c u v hT cap D orbitU orbitV
local notation "OD" => GeometricPointDataWeightedEnergy.outputs G c u v hT cap D
local notation "positiveD" => GeometricWeightedRelativeDerivativeAssembly.positive G c u v hT cap orbitU orbitV D

def chartError (w : C2ChartCoefficients.Window2)
    (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source)
    (hw : w.toWindow.image⊆ball (chartAt Domain (CompactBundleCover.centers D.ball.index) qD) D.ball.radius)
    (t : ℝ) : ℝ :=
  GeometricChartConnectionCurvatureError.error D.pair.left D.pair.right hpD D.ball.positive w hSmooth hw t

theorem chartError_le_native (w : C2ChartCoefficients.Window2)
    (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source)
    (hw : w.toWindow.image⊆ball (chartAt Domain (CompactBundleCover.centers D.ball.index) qD) D.ball.radius)
    (t : ℝ) : chartError G c u v hT cap orbitU orbitV D w hSmooth hw t≤
      GeometricNativeConnectionFeedback.coefficient G c u v hT orbitU orbitV D.ball.index D.ball.inside
        D.pair.right D.ball.positive w hSmooth hw t*
        GeometricNativeCurvatureCoveredTime.nativeEnergy G c u v hT cap D t :=
  GeometricChartConnectionCurvatureError.error_le_native D.pair.left D.pair.right hpD D.ball.positive
    w hSmooth hw (UniformSmoothCoulombBall.absorption rank) t

theorem chartError_left_at {j : Index G c} (o : GeometricTemporalCurvatureOverlap.Overlap G c D.ball.index j)
    (hw : o.leftWindow.image⊆ball (chartAt Domain (CompactBundleCover.centers D.ball.index) qD) D.ball.radius)
    (t : Icc (0 : ℝ) T) :
    chartError G c u v hT cap orbitU orbitV D (BundleOverlapWeakH1.leftWindow2 o)
      (GeometricOpenCovariantCurvatureOverlap.leftSmooth G c o) hw t=
      16*‖GeometricOpenRelativeCurvatureOverlap.leftConnection G c o D.ball.inside hw flow OD 0 t-
        GeometricOpenRelativeCurvatureOverlap.leftConnection G c o D.ball.inside hw flow OD 1 t‖^2*
      GeometricOpenRelativeCurvatureOverlap.secondLeftCriticalEnergy G c o D.ball.inside hw flow OD positiveD
        D.ball.positive t :=
  GeometricOpenConnectionCurvatureErrors.leftError_at G c o D.ball.inside hw flow OD OF D.ball.positive t

theorem chartError_right_at {j : Index G c} (o : GeometricTemporalCurvatureOverlap.Overlap G c j D.ball.index)
    (hw : o.rightWindow.image⊆ball (chartAt Domain (CompactBundleCover.centers D.ball.index) qD) D.ball.radius)
    (t : Icc (0 : ℝ) T) :
    chartError G c u v hT cap orbitU orbitV D (BundleOverlapWeakH1.rightWindow2 o)
      (GeometricOpenCovariantCurvatureOverlap.rightSmooth G c o) hw t=
      16*‖GeometricOpenRelativeCurvatureOverlap.rightConnection G c o D.ball.inside hw flow OD 0 t-
        GeometricOpenRelativeCurvatureOverlap.rightConnection G c o D.ball.inside hw flow OD 1 t‖^2*
      GeometricOpenRelativeCurvatureOverlap.secondRightCriticalEnergy G c o D.ball.inside hw flow OD positiveD
        D.ball.positive t :=
  GeometricOpenConnectionCurvatureErrors.rightError_at G c o D.ball.inside hw flow OD OF D.ball.positive t

variable {qL qR : M} (L : GeometricFiniteTemporalCutoffCover.PointData G c u v hT cap qL)
  (R : GeometricFiniteTemporalCutoffCover.PointData G c u v hT cap qR)
  (o : GeometricTemporalCurvatureOverlap.Overlap G c L.ball.index R.ball.index)
  (hwL : o.leftWindow.image⊆ball (chartAt Domain (CompactBundleCover.centers L.ball.index) qL) L.ball.radius)
  (hwR : o.rightWindow.image⊆ball (chartAt Domain (CompactBundleCover.centers R.ball.index) qR) R.ball.radius)

theorem pointData_endpoint_at (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    GeometricOpenRelativeOverlapTime.overlapError G c o L.ball.inside R.ball.inside hwL hwR flow
      (GeometricPointDataWeightedEnergy.outputs G c u v hT cap L)
      (GeometricPointDataWeightedEnergy.outputs G c u v hT cap R) OF L.ball.positive t=
      16*‖GeometricOpenRelativeCurvatureOverlap.endpoint G c o L.ball.inside R.ball.inside hwL hwR flow
        (GeometricPointDataWeightedEnergy.outputs G c u v hT cap L)
        (GeometricPointDataWeightedEnergy.outputs G c u v hT cap R) t‖^2*
      GeometricOpenRelativeCurvatureOverlap.secondDerivativeCriticalEnergy G c o L.ball.inside hwL flow
        (GeometricPointDataWeightedEnergy.outputs G c u v hT cap L)
        (GeometricWeightedRelativeDerivativeAssembly.positive G c u v hT cap orbitU orbitV L)
        L.ball.positive t ht :=
  GeometricOpenRelativeOverlapTime.overlapError_at G c o L.ball.inside R.ball.inside hwL hwR flow
    (GeometricPointDataWeightedEnergy.outputs G c u v hT cap L)
    (GeometricPointDataWeightedEnergy.outputs G c u v hT cap R) OF L.ball.positive t ht
end PointDataMatching

/-- Compose the actual native chart-error bound and causal full-ball
cover BEFORE inserting a dependent whole-overlap window. -/
theorem selected_chartError_le_causal (d : J) (w : C2ChartCoefficients.Window2)
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source)
    (hw : w.toWindow.image⊆ball
      (chartAt Domain (CompactBundleCover.centers (selected d).ball.index) (Subtype.val d))
      (selected d).ball.radius) {t : ℝ} (ht : t∈Icc 0 T) :
    chartError G c u v hT cap orbitU orbitV (selected d) w hs hw t≤
      GeometricNativeCurvatureCoveredEnergy.constant G c u v hT cap hcap orbitU orbitV (selected d)*
        (GeometricNativeConnectionFeedback.coefficient G c u v hT orbitU orbitV
          (selected d).ball.index (selected d).ball.inside (selected d).pair.right
          (selected d).ball.positive w hs hw t*E t)+
      GeometricSelectedNativeCausalFeedback.Connection.coefficient G c u v hT cap hcap orbitU orbitV d
        (selected d).ball.index (selected d).ball.inside (selected d).pair.right
        (selected d).ball.positive w hs hw t*history t := by
  have he := chartError_le_native G c u v hT cap orbitU orbitV (selected d) w hs hw t
  have hc := GeometricSelectedNativeCausalFeedback.Connection.weighted_nativeEnergy_le_causal
    G c u v hT cap hcap orbitU orbitV d (selected d).ball.index (selected d).ball.inside
    (selected d).pair.right (selected d).ball.positive w hs hw ht
  exact he.trans hc

variable (a b : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)
  (hne : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV
    (GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV a) b).Nonempty)
local notation "o" => GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV (selected a) b hne
local notation "hwL" => GeometricNativeOverlapWindow.left_image_subset G c u v hT cap hcap orbitU orbitV (selected a) b hne
local notation "hwR" => GeometricNativeOverlapWindow.right_image_subset G c u v hT cap hcap orbitU orbitV (selected a) b hne
local notation "iL" => GeometricFiniteTemporalCutoffCover.Ball.index
  (GeometricFiniteTemporalCutoffCover.PointData.ball (selected b))
local notation "iR" => GeometricFiniteTemporalCutoffCover.Ball.index
  (GeometricFiniteTemporalCutoffCover.PointData.ball (selected a))
local notation "hBL" => GeometricFiniteTemporalCutoffCover.Ball.inside
  (GeometricFiniteTemporalCutoffCover.PointData.ball (selected b))
local notation "hBR" => GeometricFiniteTemporalCutoffCover.Ball.inside
  (GeometricFiniteTemporalCutoffCover.PointData.ball (selected a))
local notation "hrL" => GeometricFiniteTemporalCutoffCover.Ball.positive
  (GeometricFiniteTemporalCutoffCover.PointData.ball (selected b))
local notation "hrR" => GeometricFiniteTemporalCutoffCover.Ball.positive
  (GeometricFiniteTemporalCutoffCover.PointData.ball (selected a))
local notation "VL" => GeometricFiniteTemporalCutoffCover.Pair.right
  (GeometricFiniteTemporalCutoffCover.PointData.pair (selected b))
local notation "VR" => GeometricFiniteTemporalCutoffCover.Pair.right
  (GeometricFiniteTemporalCutoffCover.PointData.pair (selected a))
local notation "UL" => GeometricPointDataWeightedEnergy.outputs G c u v hT cap (selected b)
local notation "UR" => GeometricPointDataWeightedEnergy.outputs G c u v hT cap (selected a)
local notation "wL" => BundleOverlapWeakH1.leftWindow2 o
local notation "wR" => BundleOverlapWeakH1.rightWindow2 o
local notation "sL" => GeometricOpenCovariantCurvatureOverlap.leftSmooth G c o
local notation "sR" => GeometricOpenCovariantCurvatureOverlap.rightSmooth G c o
local notation "actualError" => GeometricNativeDerivativeCoveredComparison.overlapError
  G c u v hT cap hcap orbitU orbitV (selected a) b hne
local notation "endpointError" => GeometricSelectedDerivativeEndpointCausal.endpointError
  G c u v hT cap hcap orbitU orbitV a b hne
local notation "endpointCoefficient" => GeometricSelectedDerivativeEndpointCausal.causalCoefficient
  G c u v hT cap hcap orbitU orbitV a b hne
local notation "leftError" => chartError G c u v hT cap orbitU orbitV (selected b) wL sL hwL
local notation "rightError" => chartError G c u v hT cap orbitU orbitV (selected a) wR sR hwR
local notation "leftCoefficient" => GeometricNativeConnectionFeedback.coefficient G c u v hT orbitU orbitV
  iL hBL VL hrL wL sL hwL
local notation "rightCoefficient" => GeometricNativeConnectionFeedback.coefficient G c u v hT orbitU orbitV
  iR hBR VR hrR wR sR hwR
local notation "leftCausal" => GeometricSelectedNativeCausalFeedback.Connection.coefficient
  G c u v hT cap hcap orbitU orbitV b iL hBL VL hrL wL sL hwL
local notation "rightCausal" => GeometricSelectedNativeCausalFeedback.Connection.coefficient
  G c u v hT cap hcap orbitU orbitV a iR hBR VR hrR wR sR hwR
local notation "CL" => GeometricNativeCurvatureCoveredEnergy.constant G c u v hT cap hcap orbitU orbitV (selected b)
local notation "CR" => GeometricNativeCurvatureCoveredEnergy.constant G c u v hT cap hcap orbitU orbitV (selected a)

/-- The endpoint-critical and BOTH connection-critical terms are exactly
the pre-existing genuine error classes, not a compatibility premise. -/
theorem overlapError_eq (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    actualError t=endpointError t+leftError t+rightError t := by
  dsimp only [GeometricSelectedDerivativeEndpointCausal.endpointError]
  rw [GeometricNativeDerivativeCoveredComparison.overlapError_at
      G c u v hT cap hcap orbitU orbitV (selected a) b hne t ht,
    pointData_endpoint_at G c u v hT cap orbitU orbitV (selected b) (selected a) o hwL hwR t ht,
    chartError_left_at G c u v hT cap orbitU orbitV (selected b) o hwL t,
    chartError_right_at G c u v hT cap orbitU orbitV (selected a) o hwR t]

theorem leftCoefficient_eq (t : ℝ) :
    leftCoefficient t=GeometricOpenConnectionCurvatureErrors.leftCoefficient G c o hBL hwL flow UL OF hrL t := rfl

theorem rightCoefficient_eq (t : ℝ) :
    rightCoefficient t=GeometricOpenConnectionCurvatureErrors.rightCoefficient G c o hBR hwR flow UR OF hrR t := rfl

theorem leftError_le_causal {t : ℝ} (ht : t∈Icc 0 T) :
    leftError t≤CL*(leftCoefficient t*E t)+leftCausal t*history t := by
  exact selected_chartError_le_causal G c u v hT cap hcap orbitU orbitV b wL sL hwL ht

theorem rightError_le_causal {t : ℝ} (ht : t∈Icc 0 T) :
    rightError t≤CR*(rightCoefficient t*E t)+rightCausal t*history t := by
  exact selected_chartError_le_causal G c u v hT cap hcap orbitU orbitV a wR sR hwR ht

def energyCoefficient (t : ℝ) : ℝ := CL*leftCoefficient t+CR*rightCoefficient t

def historyCoefficient (t : ℝ) : ℝ := endpointCoefficient t+leftCausal t+rightCausal t

theorem overlapError_le_causal (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    actualError t≤energyCoefficient G c u v hT cap hcap orbitU orbitV a b hne t*E t+
      historyCoefficient G c u v hT cap hcap orbitU orbitV a b hne t*history t := by
  rw [overlapError_eq G c u v hT cap hcap orbitU orbitV a b hne t ht]
  have he : endpointError t≤endpointCoefficient t*history t :=
    GeometricSelectedDerivativeEndpointCausal.endpointError_le_causal
      G c u v hT cap hcap orbitU orbitV a b hne t.property
  have hl := leftError_le_causal G c u v hT cap hcap orbitU orbitV a b hne t.property
  have hr := rightError_le_causal G c u v hT cap hcap orbitU orbitV a b hne t.property
  exact (add_le_add (add_le_add he hl) hr).trans_eq
    (by dsimp only [energyCoefficient,historyCoefficient];ring)

theorem overlapError_le_causal_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    actualError t≤energyCoefficient G c u v hT cap hcap orbitU orbitV a b hne t*E t+
      historyCoefficient G c u v hT cap hcap orbitU orbitV a b hne t*history t := by
  have htime : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),t∈Ioc (0 : ℝ) T := by
    rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [htime] with t ht
  exact overlapError_le_causal G c u v hT cap hcap orbitU orbitV a b hne ⟨t,ht.1.le,ht.2⟩ ht.1

theorem energyCoefficient_integrable :
    IntegrableOn (energyCoefficient G c u v hT cap hcap orbitU orbitV a b hne) (Icc 0 T) volume :=
  ((GeometricNativeConnectionFeedback.coefficient_integrable G c u v hT orbitU orbitV
      iL hBL VL hrL wL sL hwL).const_mul _).add
    ((GeometricNativeConnectionFeedback.coefficient_integrable G c u v hT orbitU orbitV
      iR hBR VR hrR wR sR hwR).const_mul _)

variable (hJoint : UniformParentJointSourceRealization.Joint G c u v orbitU orbitV)

include hJoint in
theorem historyCoefficient_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (historyCoefficient G c u v hT cap hcap orbitU orbitV a b hne) (Icc 0 τ) volume :=
  ((GeometricSelectedDerivativeEndpointCausal.causalCoefficient_integrable
      G c u v hT cap hcap orbitU orbitV a b hne hJoint hτ0 hτT).add
    (GeometricSelectedNativeCausalFeedback.Connection.coefficient_integrable
      G c u v hT cap hcap orbitU orbitV b iL hBL VL hrL wL sL hwL hJoint hτ0 hτT)).add
    (GeometricSelectedNativeCausalFeedback.Connection.coefficient_integrable
      G c u v hT cap hcap orbitU orbitV a iR hBR VR hrR wR sR hwR hJoint hτ0 hτT)

include hJoint in
theorem causalRhs_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t=>energyCoefficient G c u v hT cap hcap orbitU orbitV a b hne t*E t+
      historyCoefficient G c u v hT cap hcap orbitU orbitV a b hne t*history t) (Icc 0 τ) volume := by
  have hE : Continuous E := GeometricFiniteHodgeEnergy.energy_continuous G c u v hT cap
    (Subtype.val : J→M) selected
  have hY := (energyCoefficient_integrable G c u v hT cap hcap orbitU orbitV a b hne).mono_set
    (Icc_subset_Icc_right hτT.le)
  have hZ := historyCoefficient_integrable G c u v hT cap hcap orbitU orbitV a b hne hJoint hτ0 hτT
  exact (hY.mul_continuousOn hE.continuousOn isCompact_Icc).add
    (hZ.mul_continuousOn
      ((GeometricSelectedNativeCausalFeedback.history_continuousOn G c u v hT cap hcap orbitU orbitV).mono
        (Icc_subset_Icc_right hτT.le)) isCompact_Icc)

end
end YangMillsUniqueness.Geometry.GeometricSelectedDerivativeOverlapCausal
