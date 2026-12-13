import YangMillsUniqueness.Geometry.FixedRoughSmoothCutoffReactionEstimate
import YangMillsUniqueness.Geometry.MetricCutoffCovariantGradient
import YangMillsUniqueness.Geometry.SupportedSourceCutoffKato
import YangMillsUniqueness.Geometry.MetricCutoffAnnularForcingTime

/-! Actual curvature reaction absorption for the SAME localized source velocity.
Smallness is an explicit norm of the actual curvature on the same region W. -/
namespace YangMillsUniqueness.Geometry.CutoffVelocityAbsorptionConstants
noncomputable section
open Bundle Manifold Spatial WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M) (s : IntrinsicMetricPatch.Patch p)
def rowFactor : ℝ := 3*(CovariantKatoSobolev.scalarConstant : ℝ)^2
def reactionScale : ℝ := 4*MetricSourceCurvatureReactionEstimate.parentConstant (rank := rank) s*rowFactor
def reactionThreshold : ℝ := 1/(2*(MetricCutoffCovariantGradient.twoFactor p s+1))
def curvatureThreshold : ℝ := reactionThreshold p s/(reactionScale (rank := rank) p s+1)
def energyConstant : ℝ := reactionThreshold p s*MetricCutoffCovariantGradient.gammaSquare (rank := rank) p s*
  MetricCutoffCovariantGradient.oneFactor p s+2*MetricOneFormBackgroundEstimate.energyBound (rank := rank) p s
def forcingConstant : ℝ := 8*MetricOneFormAnnularYoung.parentConstant p s+reactionThreshold p s

theorem rowFactor_nonneg : 0≤rowFactor := mul_nonneg (by norm_num) (sq_nonneg _)
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem reactionScale_nonneg : 0≤reactionScale (rank := rank) p s :=
  mul_nonneg (mul_nonneg (by norm_num) (MetricSourceCurvatureReactionEstimate.parentConstant_pos s).le) rowFactor_nonneg
theorem reactionThreshold_pos : 0<reactionThreshold p s := by
  unfold reactionThreshold
  exact div_pos (by norm_num) (mul_pos (by norm_num) (by linarith [MetricCutoffCovariantGradient.twoFactor_nonneg p s]))
theorem curvatureThreshold_pos : 0<curvatureThreshold (rank := rank) p s :=
  div_pos (reactionThreshold_pos p s) (by linarith [reactionScale_nonneg (rank := rank) p s])
theorem energyConstant_nonneg : 0≤energyConstant (rank := rank) p s :=
  add_nonneg (mul_nonneg (mul_nonneg (reactionThreshold_pos p s).le
    (MetricCutoffCovariantGradient.gammaSquare_nonneg (rank := rank) p s))
    (MetricCutoffCovariantGradient.oneFactor_nonneg p s))
    (mul_nonneg (by norm_num) (MetricOneFormBackgroundEstimate.energyBound_nonneg p s))
theorem forcingConstant_nonneg : 0≤forcingConstant p s :=
  add_nonneg (mul_nonneg (by norm_num) (MetricOneFormAnnularYoung.parentConstant_nonneg p s)) (reactionThreshold_pos p s).le

theorem threshold_mul_le_half : reactionThreshold p s*MetricCutoffCovariantGradient.twoFactor p s≤1/2 := by
  have ha := MetricCutoffCovariantGradient.twoFactor_nonneg p s
  have hd : 0<2*(MetricCutoffCovariantGradient.twoFactor p s+1) := by positivity
  change (1/(2*(MetricCutoffCovariantGradient.twoFactor p s+1)))*MetricCutoffCovariantGradient.twoFactor p s≤_
  rw [one_div,mul_comm,←div_eq_mul_inv]
  exact (div_le_iff₀ hd).mpr (by linarith)

theorem scale_curvatureThreshold_le : reactionScale (rank := rank) p s*curvatureThreshold (rank := rank) p s≤reactionThreshold p s := by
  have hd : 0<reactionScale (rank := rank) p s+1 := by linarith [reactionScale_nonneg (rank := rank) p s]
  unfold curvatureThreshold
  rw [←mul_div_assoc]
  exact (div_le_iff₀ hd).mpr (by nlinarith [reactionThreshold_pos p s])

theorem quarter_form {y d f e c x z a b : ℝ}
    (h : y+2*(1-1/4)*d≤(2*a/(1/4))*f+4*(c*x*z)+2*b*e) :
    y+(3/2)*d≤8*a*f+4*c*x*z+2*b*e := by
  calc
    _ = y+2*(1-1/4)*d := by ring
    _ ≤ _ := h
    _ = _ := by ring

theorem scalar_absorb {e' d f e c x z k a b η ca cb : ℝ}
    (hd : 0≤d) (hf : 0≤f) (he : 0≤e) (ha : 0≤a) (hb : 0≤b)
    (hc : 0≤4*c*x)
    (hineq : e'+(3/2)*d≤8*ca*f+4*c*x*z+2*cb*e)
    (hz : z≤k*(a*d+f+b*e)) (hsmall : 4*c*x*k≤η) (hhalf : η*a≤1/2) :
    e'+d≤(η*b+2*cb)*e+(8*ca+η)*f := by
  have h1 := mul_le_mul_of_nonneg_left hz hc
  have h2 := mul_le_mul_of_nonneg_right hsmall
    (add_nonneg (add_nonneg (mul_nonneg ha hd) hf) (mul_nonneg hb he))
  have h3 := mul_le_mul_of_nonneg_right hhalf hd
  nlinarith only [hineq,h1,h2,h3]
end
end YangMillsUniqueness.Geometry.CutoffVelocityAbsorptionConstants

namespace YangMillsUniqueness.Geometry.FixedRoughSmoothCutoffAbsorption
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

open CutoffVelocityAbsorptionConstants
variable {W : Set Domain} (hW : IsOpen W) (hWU : W⊆(CompactBundleCover.patches i).U)
  (hφW : tsupport φ⊆W)
local notation "Fw" => fun t => MetricPatchSubdomain.mapLp s hW hWU 2
  (MetricRoughGaugeLocalEquation.localCurvature G c i S hG
    (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t)))
local notation "Xw" => fun (t : ℝ) (ht : t∈Ioo 0 T) => MetricPatchSubdomain.mapLp s hW hWU 4
  (ActualSourceCurvatureReaction.cutoffFour G c i hV hKV B hB φ hφ.continuous ht)

include hV hKV hB hLie hφs hW hWU hφW in
omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem norm_cutoff_sq_le (t : ℝ) (ht : t∈Ioo 0 T) :
    ‖Xw t ht‖^2≤rowFactor*(MetricCutoffCovariantGradient.twoFactor p s*
      (∫ x,φ x^2*gradientDensity p (B t) (velocity B t) x)+
      FixedRoughSmoothAnnularForcingTime.forcing φ B t+
      MetricCutoffCovariantGradient.gammaSquare (rank := rank) p s*
        MetricCutoffCovariantGradient.oneFactor p s*Eφ t) := by
  have hφU : tsupport φ⊆(s).U := hφW.trans hWU
  have hA (a : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => B t y a) (s).U :=
    (JointSmoothSourceVelocity.spatial_smooth B hB ht a).mono (fun _ hy => hKV ((s).patch_compact hy))
  have hP (a : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => velocity B t y a) (s).U :=
    fun y hy => (FixedRoughSmoothVelocityEvolution.velocity_spatial_contDiffAt hV B hB ht
      (hKV ((s).patch_compact hy)) a).contDiffWithinAt
  have hk := ActualSourceCutoffKato.norm_actual_cutoff_sq_le G c i hV hKV B hB φ
    (hφ.of_le (by simp)) hφs hφU
    (fun τ hτ x hx n => hLie τ hτ x (hKV ((s).patch_compact hx)) n) hW hWU hφW ht
  change ‖Xw t ht‖^2≤(CovariantKatoSobolev.scalarConstant : ℝ)^2*
    (∫ x,MetricCutoffCovariantGradient.rowSquare (B t) φ (velocity B t) x ∂domainMeasure W) at hk
  rw [MetricCutoffCovariantGradient.integral_rowSquare_restrict (B t) φ (velocity B t) hφW] at hk
  have hm := MetricCutoffCovariantGradient.integral_rowSquare_le p s (s).open_patch (s).patch_compact
    (B t) (velocity B t) hA hP φ hφ hφs hφU
  have hE : (∫ x,φ x^2*oneDensity p (velocity B t) (velocity B t) x)=Eφ t :=
    (MetricCutoffBackgroundEnergy.energy_eq_global_integral s φ hφ.continuous.continuousOn hφU
      (JointSmoothMetricVelocityEnergy.velocityPath hV B hB s hKV t) (velocity B t)
      (FixedRoughSmoothAnnularForcingTime.sourcePath_ae s hV hKV B hB ht)).symm
  rw [hE] at hm
  exact hk.trans ((mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans_eq (by dsimp only [rowFactor,FixedRoughSmoothAnnularForcingTime.forcing];ring))

include hV hKV hB hw hLie hImage hφs hW hWU hφW in
theorem deriv_add_dissipation_le (hT : 0<T) {t : ℝ} (ht : t∈Ioo 0 T)
    (hsmall : ‖Fw t‖≤curvatureThreshold (rank := rank) p s) :
    deriv Eφ t+(∫ x,φ x^2*gradientDensity p (B t) (velocity B t) x)≤
      energyConstant (rank := rank) p s*Eφ t+
        forcingConstant p s*FixedRoughSmoothAnnularForcingTime.forcing φ B t := by
  have he := FixedRoughSmoothCutoffReactionEstimate.deriv_add_dissipation_le G c i S D hG u hV hKV B hB
    hw hLie hImage φ hφ hφs hW hWU hφW hT ht (show (0 : ℝ)<1/4 by norm_num)
  have hz := norm_cutoff_sq_le G c i hV hKV B hB hLie φ hφ hφs hW hWU hφW t ht
  have hs := (mul_le_mul_of_nonneg_left hsmall (reactionScale_nonneg (rank := rank) p s)).trans
    (scale_curvatureThreshold_le (rank := rank) p s)
  have hd := cutoff_gradient_nonneg p (s).patch_target (B t) (velocity B t) φ (hφW.trans hWU)
  have hnD : 0≤∫ x,φ x^2*gradientDensity p (B t) (velocity B t) x := integral_nonneg hd
  have hnE := JointSmoothMetricCutoffVelocityEnergy.energy_nonneg hV B hB s hKV φ hφ.continuous.continuousOn t
  have hnF := FixedRoughSmoothAnnularForcingTime.forcing_nonneg φ B t
  have hquarter : deriv Eφ t+(3/2)*(∫ x,φ x^2*gradientDensity p (B t) (velocity B t) x)≤
      8*MetricOneFormAnnularYoung.parentConstant p s*FixedRoughSmoothAnnularForcingTime.forcing φ B t+
      4*MetricSourceCurvatureReactionEstimate.parentConstant (rank := rank) s*‖Fw t‖*‖Xw t ht‖^2+
      2*MetricOneFormBackgroundEstimate.energyBound (rank := rank) p s*Eφ t := quarter_form he
  have hscale : 4*MetricSourceCurvatureReactionEstimate.parentConstant (rank := rank) s*‖Fw t‖*rowFactor≤
      reactionThreshold p s := by
    calc
      _ = reactionScale (rank := rank) p s*‖Fw t‖ := by unfold reactionScale;ring
      _ ≤ _ := hs
  have hr := scalar_absorb
    (e' := deriv Eφ t) (d := ∫ x,φ x^2*gradientDensity p (B t) (velocity B t) x)
    (f := FixedRoughSmoothAnnularForcingTime.forcing φ B t) (e := Eφ t)
    (c := MetricSourceCurvatureReactionEstimate.parentConstant (rank := rank) s) (x := ‖Fw t‖)
    (z := ‖Xw t ht‖^2) (k := rowFactor) (a := MetricCutoffCovariantGradient.twoFactor p s)
    (b := MetricCutoffCovariantGradient.gammaSquare (rank := rank) p s*MetricCutoffCovariantGradient.oneFactor p s)
    (η := reactionThreshold p s) (ca := MetricOneFormAnnularYoung.parentConstant p s)
    (cb := MetricOneFormBackgroundEstimate.energyBound (rank := rank) p s)
    hnD hnF hnE (MetricCutoffCovariantGradient.twoFactor_nonneg p s)
    (mul_nonneg (MetricCutoffCovariantGradient.gammaSquare_nonneg (rank := rank) p s)
      (MetricCutoffCovariantGradient.oneFactor_nonneg p s))
    (mul_nonneg (mul_nonneg (by norm_num) (MetricSourceCurvatureReactionEstimate.parentConstant_pos s).le) (norm_nonneg _))
    hquarter hz hscale (threshold_mul_le_half p s)
  simpa only [energyConstant,forcingConstant,mul_assoc] using hr

end
end YangMillsUniqueness.Geometry.FixedRoughSmoothCutoffAbsorption
