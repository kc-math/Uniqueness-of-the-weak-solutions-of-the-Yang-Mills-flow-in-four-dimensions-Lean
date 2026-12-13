import YangMillsUniqueness.Geometry.FixedRoughSmoothCutoffEnergyEstimate
import YangMillsUniqueness.Geometry.MetricSourceCurvatureReactionEstimate

/-! The SAME actual cutoff energy and curvature reaction on a smaller open region. -/
namespace YangMillsUniqueness.Geometry.FixedRoughSmoothCutoffReactionEstimate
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
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

theorem abs_eq_norm_of_eq (a b : ℝ) (h : a=b) : |a|=‖b‖ := by
  rw [h,Real.norm_eq_abs]

theorem scalar_pair_right (H : Matrix (Fin 4) (Fin 4) ℝ) (a : ℝ)
    (P Q : Fin 4 → MatrixFiber rank) :
    (∑ j : Fin 4,∑ k : Fin 4,H j k*inner ℝ (P j) (a • Q k))=
      a*(∑ j : Fin 4,∑ k : Fin 4,H j k*inner ℝ (P j) (Q k)) := by
  simp only [real_inner_smul_right,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem reaction_pair_eq_raw (t : ℝ) {x : Domain} (hx : x∈(s).U) :
    φ x^2*oneDensity p (velocity B t)
      (reaction g (velocity B t) (fun y a b => CoordinateCurvature.curvature (B t) y a b)) x=
      ActualSourceCurvatureReaction.rawDensity G c i B φ t x := by
  rw [oneDensity_symm p _ _ ((s).patch_target hx),
    oneDensity_eq_riemannian p _ _ ((s).patch_target hx)]
  unfold ActualSourceCurvatureReaction.rawDensity
  rw [scalar_pair_right]
  ring

variable {W : Set Domain} (hW : IsOpen W) (hWU : W⊆(CompactBundleCover.patches i).U)
  (hφW : tsupport φ⊆W)
local notation "Fw" => fun t => MetricPatchSubdomain.mapLp s hW hWU 2
  (MetricRoughGaugeLocalEquation.localCurvature G c i S hG
    (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t)))
local notation "Xw" => fun (t : ℝ) (ht : t∈Ioo 0 T) => MetricPatchSubdomain.mapLp s hW hWU 4
  (ActualSourceCurvatureReaction.cutoffFour G c i hV hKV B hB φ hφ.continuous ht)

include hW hWU hφW in
omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem reaction_integral_eq_raw (t : ℝ) :
    (∫ x,φ x^2*oneDensity p (velocity B t)
      (reaction g (velocity B t) (fun y a b => CoordinateCurvature.curvature (B t) y a b)) x)=
      ∫ x,ActualSourceCurvatureReaction.rawDensity G c i B φ t x ∂domainMeasure W := by
  rw [←cutoff_integral_eq W hW.measurableSet φ _ hφW]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
  exact reaction_pair_eq_raw G c i B φ t (hWU hx)

include hV hKV hB hw hImage hW hWU hφW in
theorem reaction_abs_le {t : ℝ} (ht : t∈Ioo 0 T) :
    |∫ x,φ x^2*oneDensity p (velocity B t)
      (reaction g (velocity B t) (fun y a b => CoordinateCurvature.curvature (B t) y a b)) x|≤
      MetricSourceCurvatureReactionEstimate.parentConstant (rank := rank) s*‖Fw t‖*‖Xw t ht‖^2 := by
  exact (abs_eq_norm_of_eq _ _ (reaction_integral_eq_raw G c i B φ hW hWU hφW t)).trans_le
    (ActualSourceCurvatureReaction.norm_raw_integral_le G c i S D hG u hV hKV B hB φ hφ.continuous
      hw hImage hW hWU ht)

include hV hKV hB hw hImage hW hWU hφW in
theorem reaction_abs_le_metric {t : ℝ} (ht : t∈Ioo 0 T) :
    |∫ x,φ x^2*oneDensity p (velocity B t)
      (reaction g (velocity B t) (fun y a b => CoordinateCurvature.curvature (B t) y a b)) x|≤
      (MetricSourceCurvatureReactionEstimate.parentConstant (rank := rank) s*
        MetricSourceCurvatureReactionEstimate.curvatureMetricFactor s)*
        Real.sqrt ((MetricPatchSubdomain.patch s hW hWU).tensorEnergy (Fw t))*‖Xw t ht‖^2 := by
  exact (abs_eq_norm_of_eq _ _ (reaction_integral_eq_raw G c i B φ hW hWU hφW t)).trans_le
    (ActualSourceCurvatureReaction.norm_raw_integral_le_metric G c i S D hG u hV hKV B hB φ hφ.continuous
      hw hImage hW hWU ht)

include hV hKV hB hw hLie hImage hφs hW hWU hφW in
theorem deriv_add_dissipation_le (hT : 0<T) {t : ℝ} (ht : t∈Ioo 0 T)
    {ε : ℝ} (hε : 0<ε) :
    deriv Eφ t+2*(1-ε)*(∫ x,φ x^2*gradientDensity p (B t) (velocity B t) x)≤
      (2*MetricOneFormAnnularYoung.parentConstant p s/ε)*
        (∫ x,MetricOneFormAnnularYoung.coordinateError φ (velocity B t) x)+
        4*(MetricSourceCurvatureReactionEstimate.parentConstant (rank := rank) s*‖Fw t‖*‖Xw t ht‖^2)+
        2*MetricOneFormBackgroundEstimate.energyBound (rank := rank) p s*Eφ t := by
  have hφU : tsupport φ⊆(s).U := hφW.trans hWU
  have he := FixedRoughSmoothCutoffEnergyEstimate.deriv_add_dissipation_le G c i S D hG u hV hKV B hB
    hw hLie hImage φ hφ hφs hφU hT ht hε
  have hr := reaction_abs_le G c i S D hG u hV hKV B hB hw hImage φ hφ hW hWU hφW ht
  exact he.trans (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left hr (by norm_num)) _) _)

end
end YangMillsUniqueness.Geometry.FixedRoughSmoothCutoffReactionEstimate
