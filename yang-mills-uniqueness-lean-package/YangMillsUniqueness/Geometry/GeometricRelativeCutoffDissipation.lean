import YangMillsUniqueness.Geometry.GeometricRelativeCutoffInverseRecovery
import YangMillsUniqueness.Geometry.GeometricPhysicalLocalizedHodge

/-! The SAME localized old native relative derivative is bounded using the
actual physical Hodge gradient and its SAME dissipation and error fields.
The scalar product rule retains dpsi, and no whole-ball recovery is used. -/
namespace YangMillsUniqueness.Spatial.CutoffRelativeCovariantBound
noncomputable section
open MeasureTheory Geometry Set Metric Filter Gauge WeakCoulombAlignment
open scoped ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (w : NonlinearChartMeasure.Window)
  {ψ : Domain → ℝ} (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ w.chart.source)

def derivativeCutoff (q : Lp (MatrixFiber rank) 2 w.sourceMeasure) :
    Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  CompactScalarGradient.gradient w ψ hψ q 0

theorem derivativeCutoff_ae (q : Lp (MatrixFiber rank) 2 w.sourceMeasure) :
    derivativeCutoff w hψ q =ᵐ[w.sourceMeasure]
      fun x => WeakCutoff.tensor (WeakCutoff.scalarGradient ψ x) (q x) := by
  filter_upwards [CompactScalarGradient.gradient_ae w ψ hψ q 0,
    Lp.coeFn_zero (CoefficientFiber rank) 2 w.sourceMeasure] with x hg hz
  change CompactScalarGradient.gradient w ψ hψ q 0 x=_
  rw [hg,WeakCutoff.cutoffGradient_eq,hz]
  simp only [Pi.zero_apply,smul_zero,add_zero]

theorem norm_derivativeCutoff_le (q : Lp (MatrixFiber rank) 2 w.sourceMeasure)
    {L : ℝ} (hdψ : ∀ x∈w.U,‖WeakCutoff.scalarGradient ψ x‖≤L) :
    ‖derivativeCutoff w hψ q‖≤L*‖q‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [derivativeCutoff_ae w hψ q,ae_restrict_mem w.open_patch.measurableSet] with x he hx
  rw [he,WeakCutoff.norm_tensor]
  exact mul_le_mul_of_nonneg_right (hdψ x hx) (norm_nonneg _)

theorem product_identity (q : Lp (MatrixFiber rank) 2 w.sourceMeasure)
    (D C : Lp (CoefficientFiber rank) 2 w.sourceMeasure)
    (a : Lp (CoefficientFiber rank) 4 w.sourceMeasure)
    (q₄ : Lp (MatrixFiber rank) 4 w.sourceMeasure)
    (hq₄ : q₄ =ᵐ[w.sourceMeasure] fun x => ψ x • q x)
    (hC : C =ᵐ[w.sourceMeasure] fun x => D x+WeakNeumannSolver.coefficientBracket (a x) (q x)) :
    CompactScalarGradient.multiply w ψ hψ.continuousOn 2 C=
      CompactScalarGradient.gradient w ψ hψ q D-derivativeCutoff w hψ q+
        WeakNeumannSolver.bracketL w.sourceMeasure a q₄ := by
  apply Lp.ext
  filter_upwards [CompactScalarGradient.multiply_ae w ψ hψ.continuousOn 2 C,
    CompactScalarGradient.gradient_ae w ψ hψ q D,derivativeCutoff_ae w hψ q,
    WeakNeumannSolver.bracketL_ae w.sourceMeasure a q₄,hq₄,hC,
    Lp.coeFn_add (CompactScalarGradient.gradient w ψ hψ q D-derivativeCutoff w hψ q)
      (WeakNeumannSolver.bracketL w.sourceMeasure a q₄),
    Lp.coeFn_sub (CompactScalarGradient.gradient w ψ hψ q D) (derivativeCutoff w hψ q)]
    with x hm hg hd hb hq hc ha hs
  simp only [Pi.add_apply] at ha
  simp only [Pi.sub_apply] at hs
  rw [hm,ha,hs,hg,hd,hb,hq,hc]
  apply PiLp.ext
  intro j
  simp only [WeakCutoff.cutoffGradient_apply,PiLp.sub_apply,PiLp.add_apply,
    PiLp.smul_apply,WeakCutoff.tensor,WeakCutoff.scalarGradient,PiLp.toLp_apply,
    WeakNeumannSolver.coefficientBracket_apply,Ring.lie_def,Reuse.mul_real_smul,
    Reuse.real_smul_mul,smul_sub,smul_add]
  abel

theorem norm_sq_le (q : Lp (MatrixFiber rank) 2 w.sourceMeasure)
    (D C : Lp (CoefficientFiber rank) 2 w.sourceMeasure)
    (a : Lp (CoefficientFiber rank) 4 w.sourceMeasure)
    (q₄ : Lp (MatrixFiber rank) 4 w.sourceMeasure)
    (hq₄ : q₄ =ᵐ[w.sourceMeasure] fun x => ψ x • q x)
    (hC : C =ᵐ[w.sourceMeasure] fun x => D x+WeakNeumannSolver.coefficientBracket (a x) (q x))
    {L : ℝ} (_hL : 0≤L) (hdψ : ∀ x∈w.U,‖WeakCutoff.scalarGradient ψ x‖≤L) :
    ‖CompactScalarGradient.multiply w ψ hψ.continuousOn 2 C‖^2≤
      3*‖CompactScalarGradient.gradient w ψ hψ q D‖^2+3*L^2*‖q‖^2+
        12*‖a‖^2*‖q₄‖^2 := by
  rw [product_identity w hψ q D C a q₄ hq₄ hC,sub_eq_add_neg]
  have hs := GlobalCovariantTwoFormFlux.norm_three_sq_le
    (CompactScalarGradient.gradient w ψ hψ q D) (-derivativeCutoff w hψ q)
    (WeakNeumannSolver.bracketL w.sourceMeasure a q₄)
  rw [norm_neg] at hs
  have hd := pow_le_pow_left₀ (norm_nonneg _) (norm_derivativeCutoff_le w hψ q hdψ) 2
  have hb := pow_le_pow_left₀ (norm_nonneg _)
    (WeakNeumannSolver.norm_bracketL_le w.sourceMeasure a q₄) 2
  nlinarith only [hs,hd,hb]

end
end YangMillsUniqueness.Spatial.CutoffRelativeCovariantBound

namespace YangMillsUniqueness.Geometry.GeometricRelativeCutoffDissipation
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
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
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (U : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
  (V : GeometricBallTemporalCoulomb.Output G c i hBU v hT P₀)
  {q : M} (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r)
  (hpU : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hpV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU v t)) (hr : 0<r)
local notation "e" => ConstructedCommonHodgeWindow.inner U V d (1/64 : ℝ)
local notation "w" => NormalizedChartTransitionWindow.window e
local notation "ψ" => GeometricPhysicalHodgeCutoffData.normalizedCutoff G c i hBU u v U V d
local notation "hψ" => GeometricPhysicalHodgeCutoffData.normalizedCutoff_smooth G c i hBU u v U V d
local notation "hsψ" => GeometricPhysicalHodgeCutoffData.normalizedCutoff_compact G c i hBU u v U V d
local notation "hψU" => GeometricPhysicalHodgeCutoffData.normalizedCutoff_support G c i hBU u v U V d
local notation "hbψ" => (fun x _ => GeometricPhysicalHodgeCutoffData.normalizedCutoff_norm_le_one G c i hBU u v U V d x)
local notation "Lψ" => GeometricPhysicalHodgeCutoffData.derivativeBound G c i hBU u v U V d
local notation "hLψ" => GeometricPhysicalHodgeCutoffData.derivativeBound_nonneg G c i hBU u v U V d
local notation "hdψ" => (fun x _ => GeometricPhysicalHodgeCutoffData.derivative_le G c i hBU u v U V d x)
local notation "Q" => NormalizedRelativeCutoffInverseRecovery.commonValue U V e
local notation "Dq" => NormalizedRelativeCutoffInverseRecovery.commonOrdinary U V hpU hpV hr e
local notation "Rχ" => NormalizedRelativeCutoffInverseRecovery.commonRelative U V hpU hpV hr e
local notation "Aχ" => NormalizedRelativeCutoffInverseRecovery.connection U e
local notation "Fψ" => ConstructedNormalizedRelativeHodge.value U V e hψ hψU hbψ
local notation "Gψ" => GeometricLocalizedRelativeHodge.gradient G c i hBU u v U V d hpU hpV hr
local notation "μ" => NonlinearChartMeasure.Window.sourceMeasure (C2ChartCoefficients.Window2.toWindow
  (NormalizedChartTransitionWindow.window (ConstructedCommonHodgeWindow.inner U V d (1/64 : ℝ))))
local instance finite_window : IsFiniteMeasure (domainMeasure (w).U) := (w).toWindow.source_finite

theorem commonValue_eq (t : ℝ) (a c' : Fin 4) : Q t (a,c')=
    ConstructedNormalizedCurvatureFlux.curvature U e t a c'-
      ConstructedNormalizedCurvatureFlux.curvature V e t a c' :=
  GeometricRelativeDerivativeNativeTransport.values_sub w
    (NormalizedChartTransitionWindow.window_smooth e) (NormalizedChartTransitionWindow.window_image e)
    (ConstructedCompactCurvatureHodge.values U t) (ConstructedCompactCurvatureHodge.values V t) a c'

def localGradient (t : ℝ) (z' : RelativeCutoffInverseRecovery.Pair) : Lp (CoefficientFiber rank) 2 μ :=
  NonlinearChartRestriction.restrictL Measure.restrict_le_self 2 (Gψ t z'.1 z'.2)

theorem localGradient_ae (t : ℝ) (z' : RelativeCutoffInverseRecovery.Pair) :
    localGradient G c i hBU u v U V d hpU hpV hr t z' =ᵐ[μ] Gψ t z'.1 z'.2 :=
  NonlinearChartRestriction.restrictL_ae Measure.restrict_le_self 2 _

theorem hodgeValue_ae (t : ℝ) (z' : RelativeCutoffInverseRecovery.Pair) :
    Fψ t z'.1 z'.2 =ᵐ[μ] fun x => ψ x • Q t z' x := by
  have hu := ae_mono (Measure.restrict_le_self : μ≤volume)
    (CompactTwoFormHodge.value_ae (w).open_patch.measurableSet hψ hψU hbψ
      (ConstructedNormalizedCurvatureFlux.curvature U e t) z'.1 z'.2)
  have hv := ae_mono (Measure.restrict_le_self : μ≤volume)
    (CompactTwoFormHodge.value_ae (w).open_patch.measurableSet hψ hψU hbψ
      (ConstructedNormalizedCurvatureFlux.curvature V e t) z'.1 z'.2)
  have hq := Lp.coeFn_sub (ConstructedNormalizedCurvatureFlux.curvature U e t z'.1 z'.2)
    (ConstructedNormalizedCurvatureFlux.curvature V e t z'.1 z'.2)
  rw [←commonValue_eq G c i hBU u v U V d t z'.1 z'.2] at hq
  filter_upwards [hu,hv,hq,ae_mono (Measure.restrict_le_self : μ≤volume)
    (Lp.coeFn_sub
      (ConstructedNormalizedCompactHodge.curvature U e hψ hψU hbψ t z'.1 z'.2)
      (ConstructedNormalizedCompactHodge.curvature V e hψ hψU hbψ t z'.1 z'.2))] with x hu hv hq hs
  change Fψ t z'.1 z'.2 x=_ at hs
  simp only [Pi.sub_apply] at hs hq
  change ConstructedNormalizedCompactHodge.curvature U e hψ hψU hbψ t z'.1 z'.2 x=_ at hu
  change ConstructedNormalizedCompactHodge.curvature V e hψ hψU hbψ t z'.1 z'.2 x=_ at hv
  rw [hs,hu,hv,←smul_sub]
  exact congrArg (fun Z : MatrixFiber rank => ψ x • Z) hq.symm

theorem localGradient_eq_product (t : ℝ) (z' : RelativeCutoffInverseRecovery.Pair) :
    localGradient G c i hBU u v U V d hpU hpV hr t z'=
      CompactScalarGradient.gradient (w).toWindow ψ (hψ).contDiffOn (Q t z') (Dq t z') := by
  have hraw := WeakGradientOpenLocalization.restrict
    (ConstructedNormalizedRelativeHodge.weakGradient U V hpU hpV hr e hψ hsψ hψU hbψ hLψ hdψ t z'.1 z'.2)
    (subset_univ (w).U)
  have hg : WeakGradient (w).U
      (CompactScalarGradient.multiply (w).toWindow ψ (hψ).continuous.continuousOn 2 (Q t z'))
      (localGradient G c i hBU u v U V d hpU hpV hr t z') :=
    SmoothWeakGradient.weakGradient_congr hraw
      ((hodgeValue_ae G c i hBU u v U V d t z').trans
        (CompactScalarGradient.multiply_ae (w).toWindow ψ (hψ).continuous.continuousOn 2 (Q t z')).symm)
      (localGradient_ae G c i hBU u v U V d hpU hpV hr t z').symm
  exact LocalWeakGradientUniqueness.weakGradient_unique (w).open_patch _ _ _ hg
    (CompactScalarGradient.weakGradient (w).toWindow ψ (hψ).contDiffOn (Q t z') (Dq t z')
      (NormalizedRelativeCutoffInverseRecovery.common_weak U V hpU hpV hr e t z'))

def localCritical (t : ℝ) (z' : RelativeCutoffInverseRecovery.Pair) : Lp (MatrixFiber rank) 4 μ :=
  NonlinearChartRestriction.restrictL Measure.restrict_le_self 4
    (TwoFormCriticalHodge.four (Fψ t) (Gψ t)
      (ConstructedNormalizedRelativeHodge.weakGradient U V hpU hpV hr e hψ hsψ hψU hbψ hLψ hdψ t) z'.1 z'.2)

theorem localCritical_ae (t : ℝ) (z' : RelativeCutoffInverseRecovery.Pair) :
    localCritical G c i hBU u v U V d hpU hpV hr t z' =ᵐ[μ] fun x => ψ x • Q t z' x := by
  have hf : TwoFormCriticalHodge.four (Fψ t) (Gψ t)
      (ConstructedNormalizedRelativeHodge.weakGradient U V hpU hpV hr e hψ hsψ hψU hbψ hLψ hdψ t) z'.1 z'.2
      =ᵐ[μ] Fψ t z'.1 z'.2 :=
    ae_mono (Measure.restrict_le_self : μ≤volume)
      (TwoFormCriticalHodge.four_ae (Fψ t) (Gψ t)
        (ConstructedNormalizedRelativeHodge.weakGradient U V hpU hpV hr e hψ hsψ hψU hbψ hLψ hdψ t) z'.1 z'.2)
  exact (NonlinearChartRestriction.restrictL_ae Measure.restrict_le_self 4 _).trans
    (hf.trans (hodgeValue_ae G c i hBU u v U V d t z'))

theorem localizedRelative_product_identity (t : ℝ) (z' : RelativeCutoffInverseRecovery.Pair) :
    GeometricRelativeCutoffInverseRecovery.localizedRelative G c i hBU u v U V d hpU hpV hr t z'=
      localGradient G c i hBU u v U V d hpU hpV hr t z'-
        CutoffRelativeCovariantBound.derivativeCutoff (w).toWindow (hψ).contDiffOn (Q t z')+
      WeakNeumannSolver.bracketL μ (Aχ t)
        (localCritical G c i hBU u v U V d hpU hpV hr t z') := by
  have he := CutoffRelativeCovariantBound.product_identity (w).toWindow (hψ).contDiffOn (Q t z') (Dq t z')
    (Rχ t z') (Aχ t) (localCritical G c i hBU u v U V d hpU hpV hr t z')
    (localCritical_ae G c i hBU u v U V d hpU hpV hr t z')
    (NormalizedRelativeCutoffInverseRecovery.common_relation U V hpU hpV hr e t z')
  have hg := congrArg (fun H : Lp (CoefficientFiber rank) 2 μ =>
    H-CutoffRelativeCovariantBound.derivativeCutoff (w).toWindow (hψ).contDiffOn (Q t z')+
      WeakNeumannSolver.bracketL μ (Aχ t) (localCritical G c i hBU u v U V d hpU hpV hr t z'))
    (localGradient_eq_product G c i hBU u v U V d hpU hpV hr t z')
  exact he.trans hg.symm


theorem norm_localGradient_le (t : ℝ) (z' : RelativeCutoffInverseRecovery.Pair) :
    ‖localGradient G c i hBU u v U V d hpU hpV hr t z'‖≤‖Gψ t z'.1 z'.2‖ :=
  NonlinearChartRestriction.norm_restrict_le Measure.restrict_le_self 2 _

theorem norm_localCritical_le (t : ℝ) (z' : RelativeCutoffInverseRecovery.Pair) :
    ‖localCritical G c i hBU u v U V d hpU hpV hr t z'‖≤
      (SmoothBallSobolev.smoothConstant : ℝ)*‖Gψ t z'.1 z'.2‖ :=
  (NonlinearChartRestriction.norm_restrict_le Measure.restrict_le_self 4 _).trans
    (TwoFormCriticalHodge.norm_four_le (Fψ t) (Gψ t)
      (ConstructedNormalizedRelativeHodge.weakGradient U V hpU hpV hr e hψ hsψ hψU hbψ hLψ hdψ t) z'.1 z'.2)

theorem common_connection_coefficient_le {t : ℝ} (ht : t∈Icc 0 T) :
    12*‖Aχ t‖^2*(SmoothBallSobolev.smoothConstant : ℝ)^2≤1 := by
  have he := ConstructedCommonHodgeWindow.inner_small_left U V d (1/64 : ℝ) t ht
  change NormalizedSmallHodgeWindow.coefficient (1/64 : ℝ)*‖Aχ t‖^2≤(1/2 : ℝ) at he
  norm_num only [NormalizedSmallHodgeWindow.coefficient] at he
  have hn := mul_nonneg (sq_nonneg ‖Aχ t‖) (sq_nonneg (SmoothBallSobolev.smoothConstant : ℝ))
  nlinarith only [he,hn]

theorem localizedRelative_norm_sq_le {t : ℝ} (ht : t∈Icc 0 T) (z' : RelativeCutoffInverseRecovery.Pair) :
    ‖GeometricRelativeCutoffInverseRecovery.localizedRelative G c i hBU u v U V d hpU hpV hr t z'‖^2≤
      4*‖Gψ t z'.1 z'.2‖^2+3*Lψ^2*‖Q t z'‖^2 := by
  have he := CutoffRelativeCovariantBound.norm_sq_le (w).toWindow (hψ).contDiffOn (Q t z') (Dq t z')
    (Rχ t z') (Aχ t) (localCritical G c i hBU u v U V d hpU hpV hr t z')
    (localCritical_ae G c i hBU u v U V d hpU hpV hr t z')
    (NormalizedRelativeCutoffInverseRecovery.common_relation U V hpU hpV hr e t z') hLψ hdψ
  rw [←localGradient_eq_product G c i hBU u v U V d hpU hpV hr t z'] at he
  have hg := pow_le_pow_left₀ (norm_nonneg _) (norm_localGradient_le G c i hBU u v U V d hpU hpV hr t z') 2
  have hq := pow_le_pow_left₀ (norm_nonneg _) (norm_localCritical_le G c i hBU u v U V d hpU hpV hr t z') 2
  have hb := mul_le_mul_of_nonneg_left hq (by positivity : 0≤12*‖Aχ t‖^2)
  have hs := mul_le_mul_of_nonneg_right (common_connection_coefficient_le G c i hBU u v U V d ht)
    (sq_nonneg ‖Gψ t z'.1 z'.2‖)
  change ‖GeometricRelativeCutoffInverseRecovery.localizedRelative G c i hBU u v U V d hpU hpV hr t z'‖^2≤_ at he
  nlinarith only [he,hg,hb,hs]

local notation "Ev" => GeometricLocalizedRelativeHodge.valueEnergy G c i hBU u v U V d
local notation "Eg" => GeometricLocalizedRelativeHodge.gradientEnergy G c i hBU u v U V d hpU hpV hr

theorem commonValue_energy_eq (t : ℝ) : (∑ z' : RelativeCutoffInverseRecovery.Pair,‖Q t z'‖^2)=Ev t := by
  calc
    _ = ConstructedNormalizedRelativeHodge.valueEnergy U V e t := by
      simp only [Fintype.sum_prod_type,commonValue_eq G c i hBU u v U V d,ConstructedNormalizedRelativeHodge.valueEnergy]
    _ = Ev t := GeometricPhysicalLocalizedHodge.valueEnergy_eq G c i hBU u v U V d t

theorem localizedValue_norm_le (t : ℝ) (z' : RelativeCutoffInverseRecovery.Pair) :
    ‖GeometricRelativeCutoffInverseRecovery.localizedValue G c i hBU u v U V d t z'‖≤‖Q t z'‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [CompactScalarGradient.multiply_ae (w).toWindow ψ (hψ).continuous.continuousOn 2 (Q t z')] with x he
  change GeometricRelativeCutoffInverseRecovery.localizedValue G c i hBU u v U V d t z' x=_ at he
  rw [he,norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (GeometricPhysicalHodgeCutoffData.normalizedCutoff_norm_le_one G c i hBU u v U V d x)

theorem localizedValue_energy_le (t : ℝ) :
    (∑ z' : RelativeCutoffInverseRecovery.Pair,
      ‖GeometricRelativeCutoffInverseRecovery.localizedValue G c i hBU u v U V d t z'‖^2)≤Ev t := by
  rw [←commonValue_energy_eq G c i hBU u v U V d t]
  exact Finset.sum_le_sum (fun z' _ => pow_le_pow_left₀ (norm_nonneg _)
    (localizedValue_norm_le G c i hBU u v U V d t z') 2)

theorem localizedRelative_energy_le {t : ℝ} (ht : t∈Icc 0 T) :
    (∑ z' : RelativeCutoffInverseRecovery.Pair,
      ‖GeometricRelativeCutoffInverseRecovery.localizedRelative G c i hBU u v U V d hpU hpV hr t z'‖^2)≤
        4*Eg t+3*Lψ^2*Ev t := by
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun (z' : RelativeCutoffInverseRecovery.Pair) _ => localizedRelative_norm_sq_le G c i hBU u v U V d hpU hpV hr ht z')
  simpa only [Finset.sum_add_distrib,←Finset.mul_sum,GeometricLocalizedRelativeHodge.gradientEnergy,
    commonValue_energy_eq G c i hBU u v U V d t] using he

local notation "Cinv" => GeometricRelativeCutoffInverseRecovery.inverseConstant G c i hBU u v U V d
local notation "Rφ" => GeometricRelativeCutoffInverseRecovery.nativeLocalized G c i hBU u v U V d hpU hpV hr

theorem native_component_le_gradient {t : ℝ} (ht : t∈Icc 0 T) (j k : Fin 4) :
    ‖Rφ t j k‖^2≤Cinv j k*(4*Eg t+(1+3*Lψ^2)*Ev t) := by
  have he := GeometricRelativeCutoffInverseRecovery.sq_norm_nativeLocalized_le G c i hBU u v U V d hpU hpV hr t j k
  have hi := (GeometricRelativeCutoffInverseRecovery.inverseConstant_pos G c i hBU u v U V d j k).le
  have hq := localizedValue_energy_le G c i hBU u v U V d t
  have hR := localizedRelative_energy_le G c i hBU u v U V d hpU hpV hr ht
  exact he.trans ((mul_le_mul_of_nonneg_left (add_le_add hq hR) hi).trans_eq (by ring))

def nativeEnergy (t : ℝ) : ℝ := ∑ z' : RelativeCutoffInverseRecovery.Pair,‖Rφ t z'.1 z'.2‖^2
def inverseTotal : ℝ := ∑ z' : RelativeCutoffInverseRecovery.Pair,Cinv z'.1 z'.2

theorem inverseTotal_pos : 0 < inverseTotal G c i hBU u v U V d :=
  Finset.sum_pos (fun z' _ => GeometricRelativeCutoffInverseRecovery.inverseConstant_pos G c i hBU u v U V d z'.1 z'.2)
    Finset.univ_nonempty

theorem native_energy_le_gradient {t : ℝ} (ht : t∈Icc 0 T) :
    nativeEnergy G c i hBU u v U V d hpU hpV hr t≤
      inverseTotal G c i hBU u v U V d*(4*Eg t+(1+3*Lψ^2)*Ev t) := by
  exact (Finset.sum_le_sum (fun (z' : RelativeCutoffInverseRecovery.Pair) _ =>
    native_component_le_gradient G c i hBU u v U V d hpU hpV hr ht z'.1 z'.2)).trans_eq
      (by rw [←Finset.sum_mul];rfl)

local notation "d₁" => GeometricPhysicalHodgeCutoffData.datum G c i hBU u v U V d
local notation "Dφ" => GeometricPhysicalCurvatureForcingDissipation.dissipation G c i hBU u v U V d₁
local notation "Bδ" => GeometricLocalizedHodgeTime.connectionCoefficient G c i hBU u v U V d hpV hr
local notation "Cf" => GeometricLocalizedForcingDissipation.constant G c i hBU u v U V d
local notation "Cv" => GeometricLocalizedRelativeHodge.curvatureConstant G c i hBU u v U V d
local notation "Cb" => GeometricLocalizedRelativeHodge.connectionConstant

def dissipationConstant : ℝ := inverseTotal G c i hBU u v U V d*(3072*Cf)
def curvatureConstant : ℝ := inverseTotal G c i hBU u v U V d*(4*Cv+1+3*Lψ^2)
def connectionConstant : ℝ := inverseTotal G c i hBU u v U V d*(4*Cb)

theorem dissipationConstant_pos : 0 < dissipationConstant G c i hBU u v U V d :=
  mul_pos (inverseTotal_pos G c i hBU u v U V d)
    (mul_pos (by norm_num) (GeometricLocalizedForcingDissipation.constant_pos G c i hBU u v U V d))

theorem curvatureConstant_pos : 0 < curvatureConstant G c i hBU u v U V d := by
  have hv := GeometricLocalizedRelativeHodge.curvatureConstant_nonneg G c i hBU u v U V d
  exact mul_pos (inverseTotal_pos G c i hBU u v U V d) (by positivity)

theorem connectionConstant_nonneg : 0≤connectionConstant G c i hBU u v U V d :=
  mul_nonneg (inverseTotal_pos G c i hBU u v U V d).le
    (mul_nonneg (by norm_num) GeometricLocalizedRelativeHodge.connectionConstant_nonneg)

theorem native_energy_le_dissipation_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    nativeEnergy G c i hBU u v U V d hpU hpV hr t≤
      dissipationConstant G c i hBU u v U V d*Dφ t+
      curvatureConstant G c i hBU u v U V d*Ev t+
      connectionConstant G c i hBU u v U V d*Bδ t := by
  filter_upwards [GeometricPhysicalLocalizedHodge.gradient_le_dissipation_ae G c i hBU u v U V d hpU hpV hr,
    ae_restrict_mem measurableSet_Icc] with t hg ht
  have he := native_energy_le_gradient G c i hBU u v U V d hpU hpV hr ht
  have hi := (inverseTotal_pos G c i hBU u v U V d).le
  have hb := mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ)≤4))
      ((1+3*Lψ^2)*Ev t)) hi
  exact he.trans (hb.trans_eq (by
    dsimp only [dissipationConstant,curvatureConstant,connectionConstant]
    ring))

end
end YangMillsUniqueness.Geometry.GeometricRelativeCutoffDissipation
