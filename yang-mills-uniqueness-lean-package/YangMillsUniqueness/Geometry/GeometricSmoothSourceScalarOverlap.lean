import YangMillsUniqueness.Geometry.IntrinsicNodeSourceIndependence

/-! Smooth-source scalar densities of the same actual positive-time flow
agree on genuine refined principal/chart overlaps. -/
namespace YangMillsUniqueness.Geometry.GeometricSmoothSourceScalarOverlap
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric ManifoldSobolevChart
open IntrinsicThreeTensorChartTransport IntrinsicFourTensorChartTransport IntrinsicNodeSourceIndependence
open scoped Bundle ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem pull_scalar_ae (w : C2ChartCoefficients.Window2) {b : Domain} {r : ℝ}
    (hImage : w.toWindow.image⊆ball b r) {f g : Domain → ℝ}
    (he : f =ᵐ[domainMeasure (ball b r)] g) :
    (fun x => f (NonlinearChartMeasure.point w.chart x)) =ᵐ[w.sourceMeasure]
      fun x => g (NonlinearChartMeasure.point w.chart x) :=
  (NonlinearChartRestriction.quasiFrom w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hImage)).ae_eq_comp he

section SingleWindow
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p q : M) (w : C2ChartCoefficients.Window2)
  (hS : w.chart.source⊆(transition p q).source) (hA : EqOn w.chart (transition p q) w.chart.source)
  {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t)) (hr : 0<r)
  (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source) (hImage : w.toWindow.image⊆ball b r)
  (s : IntrinsicMetricPatch.Patch q) (hBU : ball b r⊆s.U)
  (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (Q : NodeSource (O.node t))
local notation "μ" => domainMeasure (ball b r)

include s hBU ht in
theorem nativeFirst_source_ae :
    IntrinsicThreeTensorEnergyTransport.nativeEnergy q O hpositive hr t =ᵐ[μ]
      firstSourceDensity (p := q) Q.image := by
  have hSource : Q.gauge.gauged (O.node (projIcc 0 T hT.le (t : ℝ))).physical=
      SmoothConnectionGauge.valueLp b r Q.image Q.smooth := by
    simpa only [projIcc_of_mem hT.le t.property] using Q.equation
  have hM (k i j : Fin 4) := nativeCorrected_node_ae q O hpositive hr s hBU
    (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩) Q.gauge Q.image Q.smooth hSource k i j
  filter_upwards [ae_all_iff.mpr (fun k : Fin 4 => ae_all_iff.mpr (fun i : Fin 4 =>
      ae_all_iff.mpr (fun j : Fin 4 => hM k i j))),
    nodeFirstDensity_source_ae s hBU (O.node t) Q.gauge Q.image Q.smooth Q.equation hr] with x hM hs
  have he : (fun k i j => NodeIntrinsicCurvatureDerivative.firstMetric s hBU
      (O.node t) Q.gauge Q.image Q.smooth i j k x)=nativeCorrected q O hpositive hr t x := by
    funext k i j
    simpa only [projIcc_of_mem hT.le t.property] using hM k i j
  change threeContraction ((metric q x)⁻¹) _ _=_
  change threeContraction ((metric q x)⁻¹) _ _=_ at hs
  rw [he] at hs
  exact hs

include hS hA s hBU ht in
theorem chartFirst_source_ae :
    (fun x => threeContraction ((metric p x)⁻¹) (chartCorrected p w O hpositive hr hSmooth hImage t x)
      (chartCorrected p w O hpositive hr hSmooth hImage t x)) =ᵐ[w.sourceMeasure]
    fun x => firstSourceDensity (p := q) Q.image (NonlinearChartMeasure.point w.chart x) := by
  have h₁ := IntrinsicThreeTensorEnergyTransport.actual_corrected_energy_ae p q w hS hA O hpositive hr hSmooth hImage
    (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩)
  have h₂ := pull_scalar_ae w hImage (nativeFirst_source_ae q O hpositive hr s hBU t ht Q)
  exact h₁.trans h₂

include hS hA hr in
theorem chartSecond_source_ae (P : DiscreteRelativeGenerator.Node G b r) (Q : NodeSource P) :
    IntrinsicFourTensorEnergyTransport.chartEnergy p q w s hBU P Q.gauge Q.image Q.smooth hSmooth hImage
      =ᵐ[w.sourceMeasure]
    fun x => IntrinsicFourTensorEnergy.sourceDensity (p := q) Q.image (NonlinearChartMeasure.point w.chart x) := by
  have h₁ := IntrinsicFourTensorEnergyTransport.actual_chart_energy_ae p q w hS hA s hBU P Q.gauge Q.image Q.smooth
    hSmooth hImage
  have h₂ := pull_scalar_ae w hImage
    (IntrinsicFourTensorEnergyTransport.nativeEnergy_source_ae q s hBU P Q.gauge Q.image Q.smooth Q.equation hr)
  exact h₁.trans h₂

end SingleWindow

section PrincipalOverlap
open CocycleWeakFlowSetting
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {i j : Index G c} (o : GeometricTemporalCurvatureOverlap.Overlap G c i j)
  (y : Domain) {bL bR : Domain} {rL rR : ℝ} (d : BundleOverlapBallRefinement.Data o y bL bR rL rR)
local notation "e" => BundleOverlapBallRefinement.window o y bL bR rL rR d
local notation "wL" => BundleOverlapWeakH1.leftWindow2 e
local notation "wR" => BundleOverlapWeakH1.rightWindow2 e
local notation "hL" => BundleOverlapBallRefinement.left_image o y bL bR rL rR d
local notation "hR" => BundleOverlapBallRefinement.right_image o y bL bR rL rR d
local notation "μ" => domainMeasure (ball y d.radius)
variable
  (hBL : ball bL rL⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
  (hBR : ball bR rR⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) j).U)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {PL : DiscreteRelativeGenerator.Node G bL rL} {PR : DiscreteRelativeGenerator.Node G bR rR}
  (U : GeometricBallTemporalCoulomb.Output G c i hBL u hT PL)
  (V : GeometricBallTemporalCoulomb.Output G c j hBR u hT PR)
  (hpositiveL : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bL
    (GeometricPhysicalBallPath.connectionPath G c i hBL u t))
  (hpositiveR : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bR
    (GeometricPhysicalBallPath.connectionPath G c j hBR u t))
  (hrL : 0<rL) (hrR : 0<rR) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ))
  (QL : NodeSource (U.node t)) (QR : NodeSource (V.node t))
local notation "sL" => GeometricCovariantCurvatureOverlap.leftSmooth G c o y d
local notation "sR" => GeometricCovariantCurvatureOverlap.rightSmooth G c o y d
local notation "LS" => nodeSource U hpositiveL t ht
local notation "RS" => nodeSource V hpositiveR t ht

def leftFirstSource (x : Domain) : ℝ :=
  firstSourceDensity (p := CompactBundleCover.centers i) QL.image ((wL).chart x)
def rightFirstSource (x : Domain) : ℝ :=
  firstSourceDensity (p := CompactBundleCover.centers j) QR.image ((wR).chart x)
def leftSecondSource (x : Domain) : ℝ :=
  IntrinsicFourTensorEnergy.sourceDensity (p := CompactBundleCover.centers i) QL.image ((wL).chart x)
def rightSecondSource (x : Domain) : ℝ :=
  IntrinsicFourTensorEnergy.sourceDensity (p := CompactBundleCover.centers j) QR.image ((wR).chart x)

include hpositiveL hpositiveR hrL hrR ht in
theorem actual_first_source_overlap_ae : rightFirstSource G c o y d hBR u V t QR =ᵐ[μ]
    leftFirstSource G c o y d hBL u U t QL := by
  have hl := chartFirst_source_ae (e).center (CompactBundleCover.centers i) wL (e).left_source (e).left_agrees
    U hpositiveL hrL sL hL (CompactBundleCover.patches i) hBL t ht QL
  have hr := chartFirst_source_ae (e).center (CompactBundleCover.centers j) wR (e).right_source (e).right_agrees
    V hpositiveR hrR sR hR (CompactBundleCover.patches j) hBR t ht QR
  filter_upwards [hl,hr,
    IntrinsicThreeTensorChartTransport.actual_metric_contraction_overlap_ae G c o y d hBL hBR u U V
      hpositiveL hpositiveR hrL hrR t ht,ae_restrict_mem measurableSet_ball] with x hl hr hc hx
  rw [NonlinearChartMeasure.point_eq (wL).chart ((wL).patch_source hx)] at hl
  rw [NonlinearChartMeasure.point_eq (wR).chart ((wR).patch_source hx)] at hr
  exact hr.symm.trans (hc.trans hl)

include hpositiveL hpositiveR hrL hrR ht in
theorem actual_second_source_overlap_ae : rightSecondSource G c o y d hBR u V t QR =ᵐ[μ]
    leftSecondSource G c o y d hBL u U t QL := by
  have hl := chartSecond_source_ae (e).center (CompactBundleCover.centers i) wL (e).left_source (e).left_agrees
    hrL sL hL (CompactBundleCover.patches i) hBL (U.node t) (LS)
  have hr := chartSecond_source_ae (e).center (CompactBundleCover.centers j) wR (e).right_source (e).right_agrees
    hrR sR hR (CompactBundleCover.patches j) hBR (V.node t) (RS)
  have hCL := secondSourceDensity_eqOn (U.node t) (LS).gauge QL.gauge (LS).image QL.image
    (LS).smooth QL.smooth (LS).equation QL.equation hrL (CompactBundleCover.patches i) hBL
  have hCR := secondSourceDensity_eqOn (V.node t) (RS).gauge QR.gauge (RS).image QR.image
    (RS).smooth QR.smooth (RS).equation QR.equation hrR (CompactBundleCover.patches j) hBR
  filter_upwards [hl,hr,
    IntrinsicFourTensorChartTransport.actual_metric_contraction_overlap_ae G c o y d hBL hBR u U V
      hpositiveL hpositiveR hrL hrR t ht,ae_restrict_mem measurableSet_ball] with x hl hr hc hx
  rw [NonlinearChartMeasure.point_eq (wL).chart ((wL).patch_source hx)] at hl
  rw [NonlinearChartMeasure.point_eq (wR).chart ((wR).patch_source hx)] at hr
  exact (hCR (hR ⟨x,hx,rfl⟩)).symm.trans
    (hr.symm.trans (hc.trans (hl.trans (hCL (hL ⟨x,hx,rfl⟩)))))

theorem leftFirstSource_continuousOn : ContinuousOn (leftFirstSource G c o y d hBL u U t QL) (ball y d.radius) :=
  (firstSourceDensity_continuousOn QL.image QL.smooth).comp
    ((wL).chart.continuousOn.mono (wL).patch_source)
    (fun _ hx => (CompactBundleCover.patches i).patch_target (hBL (hL ⟨_,hx,rfl⟩)))

theorem rightFirstSource_continuousOn : ContinuousOn (rightFirstSource G c o y d hBR u V t QR) (ball y d.radius) :=
  (firstSourceDensity_continuousOn QR.image QR.smooth).comp
    ((wR).chart.continuousOn.mono (wR).patch_source)
    (fun _ hx => (CompactBundleCover.patches j).patch_target (hBR (hR ⟨_,hx,rfl⟩)))

theorem leftSecondSource_continuousOn : ContinuousOn (leftSecondSource G c o y d hBL u U t QL) (ball y d.radius) :=
  (secondSourceDensity_continuousOn QL.image QL.smooth).comp
    ((wL).chart.continuousOn.mono (wL).patch_source)
    (fun _ hx => (CompactBundleCover.patches i).patch_target (hBL (hL ⟨_,hx,rfl⟩)))

theorem rightSecondSource_continuousOn : ContinuousOn (rightSecondSource G c o y d hBR u V t QR) (ball y d.radius) :=
  (secondSourceDensity_continuousOn QR.image QR.smooth).comp
    ((wR).chart.continuousOn.mono (wR).patch_source)
    (fun _ hx => (CompactBundleCover.patches j).patch_target (hBR (hR ⟨_,hx,rfl⟩)))

include hpositiveL hpositiveR hrL hrR ht in
theorem actual_first_source_overlap : EqOn (rightFirstSource G c o y d hBR u V t QR)
    (leftFirstSource G c o y d hBL u U t QL) (ball y d.radius) :=
  Measure.eqOn_open_of_ae_eq
    (actual_first_source_overlap_ae G c o y d hBL hBR u U V hpositiveL hpositiveR hrL hrR t ht QL QR)
    isOpen_ball (rightFirstSource_continuousOn G c o y d hBR u V t QR)
    (leftFirstSource_continuousOn G c o y d hBL u U t QL)

include hpositiveL hpositiveR hrL hrR ht in
theorem actual_second_source_overlap : EqOn (rightSecondSource G c o y d hBR u V t QR)
    (leftSecondSource G c o y d hBL u U t QL) (ball y d.radius) :=
  Measure.eqOn_open_of_ae_eq
    (actual_second_source_overlap_ae G c o y d hBL hBR u U V hpositiveL hpositiveR hrL hrR t ht QL QR)
    isOpen_ball (rightSecondSource_continuousOn G c o y d hBR u V t QR)
    (leftSecondSource_continuousOn G c o y d hBL u U t QL)

end PrincipalOverlap

end
end YangMillsUniqueness.Geometry.GeometricSmoothSourceScalarOverlap
