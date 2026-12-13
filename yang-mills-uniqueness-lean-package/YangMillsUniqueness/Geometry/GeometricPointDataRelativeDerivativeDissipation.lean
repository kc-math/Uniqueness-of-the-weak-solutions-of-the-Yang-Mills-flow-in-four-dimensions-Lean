import YangMillsUniqueness.Geometry.GeometricNativeDerivativeCutoffImageTransfer
import YangMillsUniqueness.Geometry.GeometricRelativeCutoffDissipation
import YangMillsUniqueness.Geometry.GeometricPointDataCurvatureCoercivity
import YangMillsUniqueness.Analysis.ConstructedRelativeDerivativeImageInverse

/-! Actual SAME-cutoff forward relative derivative transport and its
selected physical dissipation bound. Both Hessian terms and the frozen
dpsi-curvature/connection lower terms remain. -/
namespace YangMillsUniqueness.Geometry.GeometricPointDataRelativeDerivativeDissipation
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private theorem pull_cutoff_from_ae {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (w : C2ChartCoefficients.Window2) {b a : Domain} {r : ℝ} (hw : w.toWindow.image⊆ball b r)
    (χ : ContDiffBump a) (K : Domain→V→L[ℝ] W) (hK : ContinuousOn K w.chart.source)
    (Mχ : Lp W 2 w.sourceMeasure→L[ℝ] Lp W 2 w.sourceMeasure)
    (hM : ∀ q : Lp W 2 w.sourceMeasure,Mχ q=ᵐ[w.sourceMeasure] fun x=>χ (w.chart x) • q x)
    (F : Lp V 2 (domainMeasure (ball b r))) :
    CompactChartOperator.pullL w.toWindow K hK (NonlinearChartSobolev.image_measure_le w.toWindow hw) 2 (by norm_num)
        (SmoothBallMultiplier.multiply b r χ χ.continuous F)=
      Mχ (CompactChartOperator.pullL w.toWindow K hK
        (NonlinearChartSobolev.image_measure_le w.toWindow hw) 2 (by norm_num) F) := by
  apply Lp.ext
  filter_upwards [CompactChartOperator.pullL_ae w.toWindow K hK
      (NonlinearChartSobolev.image_measure_le w.toWindow hw) 2 (by norm_num)
      (SmoothBallMultiplier.multiply b r χ χ.continuous F),
    hM (CompactChartOperator.pullL w.toWindow K hK
      (NonlinearChartSobolev.image_measure_le w.toWindow hw) 2 (by norm_num) F),
    CompactChartOperator.pullL_ae w.toWindow K hK
      (NonlinearChartSobolev.image_measure_le w.toWindow hw) 2 (by norm_num) F,
    (NonlinearChartRestriction.quasiFrom w.toWindow
      (NonlinearChartSobolev.image_measure_le w.toWindow hw)).ae (SmoothBallMultiplier.multiply_ae b r χ χ.continuous F),
    ae_restrict_mem w.open_patch.measurableSet] with x hp hs hF hcut hx
  rw [hp,hs,hF,hcut,map_smul,NonlinearChartMeasure.point_eq _ (w.toWindow.patch_source hx)]

section ScalarPull
variable {rank : ℕ} (w : C2ChartCoefficients.Window2) {b a : Domain} {r : ℝ}
  (hw : w.toWindow.image⊆ball b r) (χ : ContDiffBump a)
local notation "hm" => NonlinearChartSobolev.image_measure_le w.toWindow hw
local notation "Mχ" => GeometricNativeDerivativeCutoffImageTransfer.multiply w χ

def principalBound : ℝ := CompactChartOperator.bound w.toWindow
  (C2ThreeTensorImageInverse.principalField (rank := rank) w)*NonlinearChartLp.pullBound w.toWindow 2

theorem principalBound_nonneg : 0≤principalBound (rank := rank) w :=
  mul_nonneg (CompactChartOperator.bound_nonneg _ _) ENNReal.toReal_nonneg

theorem norm_principalPull_le (F : Lp (C2ThreeTensorImageInverse.Fiber rank) 2 (domainMeasure (ball b r))) :
    ‖C2ThreeTensorImageInverse.principalPull w hm F‖≤principalBound (rank := rank) w*‖F‖ :=
  CompactChartOperator.norm_pullL_le w.toWindow (C2ThreeTensorImageInverse.principalField w)
    (C2ThreeTensorImageInverse.principalField_continuousOn w) hm 2 (by norm_num) F

theorem principalPull_cutoff (F : Lp (C2ThreeTensorImageInverse.Fiber rank) 2 (domainMeasure (ball b r))) :
    C2ThreeTensorImageInverse.principalPull w hm (SmoothBallMultiplier.multiply b r χ χ.continuous F)=
      Mχ (C2ThreeTensorImageInverse.principalPull w hm F) :=
  pull_cutoff_from_ae w hw χ (C2ThreeTensorImageInverse.principalField w)
    (C2ThreeTensorImageInverse.principalField_continuousOn w)
    (GeometricNativeDerivativeCutoffImageTransfer.multiply w χ)
    (GeometricNativeDerivativeCutoffImageTransfer.multiply_ae w χ) F

theorem lowerPull_cutoff (F : Lp (TensorFiber rank) 2 (domainMeasure (ball b r))) :
    C2ThreeTensorDerivativeTransport.lowerPull w hm (SmoothBallMultiplier.multiply b r χ χ.continuous F)=
      Mχ (C2ThreeTensorDerivativeTransport.lowerPull w hm F) :=
  pull_cutoff_from_ae w hw χ (C2ThreeTensorDerivativeTransport.lowerField w)
    (C2ThreeTensorDerivativeTransport.lowerField_continuousOn w)
    (GeometricNativeDerivativeCutoffImageTransfer.multiply w χ)
    (GeometricNativeDerivativeCutoffImageTransfer.multiply_ae w χ) F

theorem assemble_cutoff (C : SmoothChartTwoFormH1.Gradients rank (ball b r)) :
    SmoothBallMultiplier.multiply b r χ χ.continuous (C2ThreeTensorDerivativeTransport.assemble (ball b r) C)=
      C2ThreeTensorDerivativeTransport.assemble (ball b r)
        (fun i k=>SmoothBallMultiplier.multiply b r χ χ.continuous (C i k)) := by
  apply Lp.ext
  filter_upwards [SmoothBallMultiplier.multiply_ae b r χ χ.continuous (C2ThreeTensorDerivativeTransport.assemble (ball b r) C),
    C2ThreeTensorDerivativeTransport.assemble_ae (ball b r) C,
    C2ThreeTensorDerivativeTransport.assemble_ae (ball b r)
      (fun i k=>SmoothBallMultiplier.multiply b r χ χ.continuous (C i k)),
    ae_all_iff.mpr (fun i : Fin 4=>ae_all_iff.mpr (fun k : Fin 4=>
      SmoothBallMultiplier.multiply_ae b r χ χ.continuous (C i k)))] with x hcut hC hA hc
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro k
  rw [hA i k,hc i k,hcut]
  exact congrArg (fun q : CoefficientFiber rank=>χ x • q) (hC i k)

variable (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source)

theorem weighted_transported_eq (F : SmoothChartTwoFormH1.Fields rank 2 (ball b r))
    (C : SmoothChartTwoFormH1.Gradients rank (ball b r)) :
    Mχ (C2ThreeTensorDerivativeTransport.transported w hSmooth hw F C)=
      C2ThreeTensorImageInverse.principalPull w hm
        (SmoothBallMultiplier.multiply b r χ χ.continuous (C2ThreeTensorDerivativeTransport.assemble (ball b r) C))+
      C2ThreeTensorDerivativeTransport.lowerPull w hm
        (SmoothBallMultiplier.multiply b r χ χ.continuous (SmoothChartTwoFormCompatibility.tensor (ball b r) 2 F)) := by
  rw [C2ThreeTensorDerivativeTransport.derivatives_eq,principalPull_cutoff w hw χ,lowerPull_cutoff w hw χ,map_add]
  abel

private theorem norm_add_sq_bound {V : Type*} [SeminormedAddCommGroup V] (a b : V) :
    ‖a+b‖^2≤2*‖a‖^2+2*‖b‖^2 := by
  have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

theorem weighted_transported_energy_le (F : SmoothChartTwoFormH1.Fields rank 2 (ball b r))
    (C : SmoothChartTwoFormH1.Gradients rank (ball b r)) :
    ‖Mχ (C2ThreeTensorDerivativeTransport.transported w hSmooth hw F C)‖^2≤
      2*(principalBound (rank := rank) w)^2*
        ‖SmoothBallMultiplier.multiply b r χ χ.continuous (C2ThreeTensorDerivativeTransport.assemble (ball b r) C)‖^2+
      2*(C2ThreeTensorDerivativeTransport.lowerBound (rank := rank) w)^2*
        ‖SmoothBallMultiplier.multiply b r χ χ.continuous (SmoothChartTwoFormCompatibility.tensor (ball b r) 2 F)‖^2 := by
  rw [weighted_transported_eq w hw χ hSmooth F C]
  have hP := pow_le_pow_left₀ (norm_nonneg _) (norm_principalPull_le w hw
    (SmoothBallMultiplier.multiply b r χ χ.continuous (C2ThreeTensorDerivativeTransport.assemble (ball b r) C))) 2
  have hL := pow_le_pow_left₀ (norm_nonneg _) (C2ThreeTensorDerivativeTransport.norm_lowerPull_le w hm
    (SmoothBallMultiplier.multiply b r χ χ.continuous (SmoothChartTwoFormCompatibility.tensor (ball b r) 2 F))) 2
  rw [mul_pow] at hP hL
  exact (norm_add_sq_bound _ _).trans (by nlinarith only [hP,hL])
end ScalarPull

section ActualPointData
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (cap : Index G c→ℝ) {q : M} (D : GeometricFiniteTemporalCutoffCover.PointData G c u v hT cap q)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
local notation "iD" => D.ball.index
local notation "bD" => chartAt Domain (CompactBundleCover.centers D.ball.index) q
local notation "rD" => D.ball.radius
local notation "hBD" => D.ball.inside
local notation "UD" => D.pair.left
local notation "VD" => D.pair.right
local notation "χD" => GeometricFiniteTemporalCutoffCover.PointData.cutoff G c D

set_option linter.defProp false in
def positiveU (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bD
      (GeometricPhysicalBallPath.connectionPath G c iD hBD u t) :=
  GeometricArbitraryBallCurvatureEnergy.positive_from_orbit G c u v orbitU orbitV false iD hBD t ht

set_option linter.defProp false in
def positiveV (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bD
      (GeometricPhysicalBallPath.connectionPath G c iD hBD v t) :=
  GeometricArbitraryBallCurvatureEnergy.positive_from_orbit G c u v orbitU orbitV true iD hBD t ht
local notation "hpU" => positiveU G c u v hT cap D orbitU orbitV
local notation "hpV" => positiveV G c u v hT cap D orbitU orbitV
local notation "Cnative" => ConstructedRelativeDerivativeImageInverse.nativeDerivative UD VD hpU hpV D.ball.positive
local notation "Fnative" => ConstructedRelativeDerivativeImageInverse.nativeCurvature UD VD
local notation "EN" => GeometricRelativeCutoffDissipation.nativeEnergy G c iD hBD u v UD VD D.datum hpU hpV D.ball.positive

variable (w : C2ChartCoefficients.Window2) (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source)
  (hw : w.toWindow.image⊆ball (chartAt Domain (CompactBundleCover.centers D.ball.index) q) D.ball.radius)
local notation "hmD" => NonlinearChartSobolev.image_measure_le w.toWindow hw

def weightedRelative (t : ℝ) : Lp (C2ThreeTensorImageInverse.Fiber rank) 2 w.sourceMeasure :=
  GeometricNativeDerivativeCutoffImageTransfer.multiply w χD
    (ConstructedRelativeDerivativeImageInverse.commonDerivative UD VD hpU hpV D.ball.positive w hSmooth hw t)

def weightedEnergy (t : ℝ) : ℝ := ‖weightedRelative G c u v hT cap D orbitU orbitV w hSmooth hw t‖^2

theorem native_cutoff_energy_eq (t : ℝ) :
    ‖SmoothBallMultiplier.multiply bD rD χD (χD).continuous (Cnative t)‖^2=EN t := by
  change ‖SmoothBallMultiplier.multiply bD rD χD (χD).continuous
    (C2ThreeTensorDerivativeTransport.assemble (ball bD rD)
      (GeometricRelativeDerivativeNativeTransport.nativeRelative UD VD hpU hpV D.ball.positive t))‖^2=_
  rw [assemble_cutoff χD,C2ThreeTensorDerivativeTransport.norm_assemble_sq]
  change (∑ a : Fin 4,∑ b : Fin 4,
    ‖SmoothBallMultiplier.multiply bD rD χD (χD).continuous
      (ConstructedCovariantCurvatureDifference.relative UD VD hpU hpV D.ball.positive a b t)‖^2)=_
  simp only [GeometricRelativeCutoffDissipation.nativeEnergy,Fintype.sum_prod_type]
  rfl

theorem curvature_cutoff_at {t : ℝ} (ht : t∈Ioc 0 T) :
    SmoothBallMultiplier.multiply bD rD χD (χD).continuous (Fnative t)=
      GeometricPointDataCurvatureCoercivity.nativeCutoff G c u v hT cap D t := by
  rw [ConstructedRelativeDerivativeImageInverse.nativeCurvature_at UD VD ht]
  rfl

def relativeConstant : ℝ := 2*(principalBound (rank := rank) w)^2

def metricConstant : ℝ := 2*(C2ThreeTensorDerivativeTransport.lowerBound (rank := rank) w)^2*
  (GeometricPointDataCurvatureCoercivity.coefficient G c u v hT cap D)⁻¹

theorem relativeConstant_nonneg : 0≤relativeConstant (rank := rank) w := by
  unfold relativeConstant
  positivity

theorem metricConstant_nonneg : 0≤metricConstant G c u v hT cap D w := by
  exact mul_nonneg (by positivity)
    (inv_nonneg.mpr (GeometricPointDataCurvatureCoercivity.coefficient_pos G c u v hT cap D).le)

theorem weighted_energy_le_native {t : ℝ} (ht : t∈Ioc 0 T) :
    weightedEnergy G c u v hT cap D orbitU orbitV w hSmooth hw t≤
      relativeConstant (rank := rank) w*EN t+
        metricConstant G c u v hT cap D w*GeometricPointDataCurvatureCoercivity.energy G c u v hT cap D t := by
  have he := weighted_transported_energy_le w hw χD hSmooth
    (GeometricRelativeDerivativeNativeTransport.nativeValue UD VD t)
    (GeometricRelativeDerivativeNativeTransport.nativeRelative UD VD hpU hpV D.ball.positive t)
  change weightedEnergy G c u v hT cap D orbitU orbitV w hSmooth hw t≤
    2*(principalBound (rank := rank) w)^2*
      ‖SmoothBallMultiplier.multiply bD rD χD (χD).continuous (Cnative t)‖^2+
    2*(C2ThreeTensorDerivativeTransport.lowerBound (rank := rank) w)^2*
      ‖SmoothBallMultiplier.multiply bD rD χD (χD).continuous (Fnative t)‖^2 at he
  rw [native_cutoff_energy_eq G c u v hT cap D orbitU orbitV t,
    curvature_cutoff_at G c u v hT cap D ht] at he
  exact he.trans ((add_le_add_right (mul_le_mul_of_nonneg_left
    (GeometricPointDataCurvatureCoercivity.norm_nativeCutoff_sq_le G c u v hT cap D t)
    (by positivity)) _).trans_eq (by dsimp only [relativeConstant,metricConstant];ring))

/-- The SAME selected physical Dphi; no alternative cutoff or datum. -/
def dissipation (t : ℝ) : ℝ := GeometricPhysicalCurvatureForcingDissipation.dissipation G c iD hBD u v UD VD
  (GeometricPhysicalHodgeCutoffData.datum G c iD hBD u v UD VD D.datum) t

local notation "CD" => GeometricRelativeCutoffDissipation.dissipationConstant G c iD hBD u v UD VD D.datum
local notation "CV" => GeometricRelativeCutoffDissipation.curvatureConstant G c iD hBD u v UD VD D.datum
local notation "CB" => GeometricRelativeCutoffDissipation.connectionConstant G c iD hBD u v UD VD D.datum
local notation "Ev" => GeometricLocalizedRelativeHodge.valueEnergy G c iD hBD u v UD VD D.datum
local notation "Bδ" => GeometricLocalizedHodgeTime.connectionCoefficient G c iD hBD u v UD VD D.datum hpV D.ball.positive

theorem weighted_energy_le_dissipation_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    weightedEnergy G c u v hT cap D orbitU orbitV w hSmooth hw t≤
      relativeConstant (rank := rank) w*
        (CD*dissipation G c u v hT cap D t+CV*Ev t+CB*Bδ t)+
      metricConstant G c u v hT cap D w*GeometricPointDataCurvatureCoercivity.energy G c u v hT cap D t := by
  have htime : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),t∈Ioc (0 : ℝ) T := by
    rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [GeometricRelativeCutoffDissipation.native_energy_le_dissipation_ae G c iD hBD u v UD VD D.datum
    hpU hpV D.ball.positive,htime] with t hN ht
  exact (weighted_energy_le_native G c u v hT cap D orbitU orbitV w hSmooth hw ht).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hN (relativeConstant_nonneg w)) _)
end ActualPointData

end
end YangMillsUniqueness.Geometry.GeometricPointDataRelativeDerivativeDissipation
