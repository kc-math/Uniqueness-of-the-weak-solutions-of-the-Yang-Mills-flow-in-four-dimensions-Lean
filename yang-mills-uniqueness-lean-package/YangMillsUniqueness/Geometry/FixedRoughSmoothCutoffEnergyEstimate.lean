import YangMillsUniqueness.Geometry.FixedRoughSmoothCutoffEnergyIdentity
import YangMillsUniqueness.Geometry.MetricOneFormAnnularYoung
import YangMillsUniqueness.Geometry.MetricCutoffBackgroundEnergy

/-! Actual localized velocity energy inequality before curvature reaction absorption. -/
namespace YangMillsUniqueness.Geometry.FixedRoughSmoothCutoffEnergyEstimate
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open JointSmoothCurvatureTimeVariation JointSmoothMetricCodifferentialTime
open MetricOneFormWeitzenbock MetricOneFormCompactGreen MetricCutoffEnergyIntegrands
open scoped Bundle Topology ENNReal ContDiff BigOperators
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
  (i : Index G c)
  (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U,S x∈G.carrier)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {V : Set Domain} (hV : IsOpen V) (hKV : (CompactBundleCover.patches i).K⊆V)
  (B : ℝ → MatrixConnection rank)
  (hB : ∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain => B z.1 z.2 j) (Ioo 0 T×ˢV))
  (hw : WeakGradient (CompactBundleCover.patches i).U S D)
  (hLie : ∀ t∈Ioo 0 T,∀ x∈V,∀ j,B t x j∈G.lie)
  (hImage : ∀ t∈Ioo 0 T,MetricRoughGaugeLocalEquation.localConnection G c i S D hG
    (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)) =ᵐ[
      domainMeasure (CompactBundleCover.patches i).U] SmoothConnectionGauge.valueField (B t))
  (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
  (hφs : HasCompactSupport φ) (hφU : tsupport φ⊆(CompactBundleCover.patches i).U)
local notation "s" => CompactBundleCover.patches i
local notation "p" => CompactBundleCover.centers i
local notation "g" => metric p
local notation "Eφ" => JointSmoothMetricCutoffVelocityEnergy.energy hV B hB s hKV φ hφ.continuous.continuousOn

include hV hKV hB hφU in
omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem background_abs_le_energy {t : ℝ} (ht : t∈Ioo 0 T) :
    |∫ x,φ x^2*oneDensity p (velocity B t) (backgroundAction p (velocity B t)) x|≤
      MetricOneFormBackgroundEstimate.energyBound (rank := rank) p s*Eφ t := by
  have hq : JointSmoothMetricVelocityEnergy.velocityPath hV B hB s hKV t =ᵐ[
      domainMeasure (CompactBundleCover.patches i).U] fun x => WithLp.toLp 2 (velocity B t x) := by
    filter_upwards [JointSmoothMetricVelocityEnergy.velocityPath_ae hV B hB s hKV ht,
      ae_restrict_mem (s).open_patch.measurableSet] with x hx hu
    rw [hx]
    apply PiLp.ext
    intro j
    exact JointSmoothMetricVelocityEnergy.velocityField_component_eq hV B hB ht
      (hKV ((s).patch_compact hu)) j
  exact MetricCutoffBackgroundEnergy.background_integral_abs_le_energy s φ hφ.continuous.continuousOn
    hφU (JointSmoothMetricVelocityEnergy.velocityPath hV B hB s hKV t) (velocity B t) hq

include hV hKV hB hw hLie hImage hφs hφU in
theorem deriv_add_dissipation_le (hT : 0<T) {t : ℝ} (ht : t∈Ioo 0 T)
    {ε : ℝ} (hε : 0<ε) :
    deriv Eφ t+2*(1-ε)*(∫ x,φ x^2*gradientDensity p (B t) (velocity B t) x)≤
      (2*MetricOneFormAnnularYoung.parentConstant p s/ε)*
        (∫ x,MetricOneFormAnnularYoung.coordinateError φ (velocity B t) x)+
        4*|∫ x,φ x^2*oneDensity p (velocity B t)
          (reaction g (velocity B t) (fun y a b => CoordinateCurvature.curvature (B t) y a b)) x|+
        2*MetricOneFormBackgroundEstimate.energyBound (rank := rank) p s*Eφ t := by
  have hA (a : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => B t y a) (s).U :=
    (JointSmoothSourceVelocity.spatial_smooth B hB ht a).mono (fun _ hy => hKV ((s).patch_compact hy))
  have hP (a : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => velocity B t y a) (s).U :=
    fun y hy => (FixedRoughSmoothVelocityEvolution.velocity_spatial_contDiffAt hV B hB ht
      (hKV ((s).patch_compact hy)) a).contDiffWithinAt
  have hd := FixedRoughSmoothCutoffEnergyIdentity.energy_hasDerivAt_balance G c i S D hG u hV hKV B hB
    hw hLie hImage φ hφ hφs hφU hT ht
  have ha := MetricOneFormAnnularYoung.integral_annular_abs_le_coordinate p (s).open_patch
    (s).patch_target φ hφ (velocity B t) hP hφs hφU s (s).patch_compact (B t) hA hε
  have hb := background_abs_le_energy G c i hV hKV B hB φ hφ hφU ht
  have hn := neg_le_abs (∫ x,annularDensity p (B t) φ (velocity B t) x)
  have hr := le_abs_self (∫ x,φ x^2*oneDensity p (velocity B t)
    (reaction g (velocity B t) (fun y a b => CoordinateCurvature.curvature (B t) y a b)) x)
  have hbg := neg_le_abs (∫ x,φ x^2*oneDensity p (velocity B t) (backgroundAction p (velocity B t)) x)
  rw [hd.deriv]
  have herr : 2*(MetricOneFormAnnularYoung.parentConstant p s/ε)*
      (∫ x,MetricOneFormAnnularYoung.coordinateError φ (velocity B t) x)=
      (2*MetricOneFormAnnularYoung.parentConstant p s/ε)*
        (∫ x,MetricOneFormAnnularYoung.coordinateError φ (velocity B t) x) := by ring
  nlinarith

end
end YangMillsUniqueness.Geometry.FixedRoughSmoothCutoffEnergyEstimate
