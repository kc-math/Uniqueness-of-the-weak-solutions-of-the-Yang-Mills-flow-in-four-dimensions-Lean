import YangMillsUniqueness.Geometry.GeometricNormalizedCompactFluxTime
import YangMillsUniqueness.Geometry.NormalizedDifferenceFluxOperators
import YangMillsUniqueness.Geometry.NormalizedSmallHodgeWindow
import YangMillsUniqueness.Geometry.NormalizedWindowRefinement
import YangMillsUniqueness.Spatial.SmoothBallMultiplier

/-! The actual normalized forcing factors through a physical outer cutoff
which equals one on its actual chart image. The SAME compact divergence
then has an AE-time bound by the weighted physical velocity and curvature. -/
namespace YangMillsUniqueness.Geometry.NormalizedCutoffForcing
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p q : M} {b : Domain} {r : ℝ} (d : NormalizedChartTransitionWindow.Data p q b r)
  (κ : Domain → ℝ) (hκ : Continuous κ)
  (hOne : ∀ x∈(NormalizedChartTransitionWindow.window d).toWindow.image,κ x=1)

include hOne in
theorem weightedPull_multiply (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) :
    NormalizedOneFormMetricOperator.weightedPull d (SmoothBallMultiplier.multiply b r κ hκ A)=
      NormalizedOneFormMetricOperator.weightedPull d A := by
  let w := NormalizedChartTransitionWindow.window d
  have hm := (NonlinearChartRestriction.quasiFrom w.toWindow
    (NonlinearChartSobolev.image_measure_le w.toWindow (NormalizedChartTransitionWindow.window_image d))).ae
      (SmoothBallMultiplier.multiply_ae b r κ hκ A)
  apply Lp.ext
  filter_upwards [NormalizedOneFormMetricOperator.weightedPull_chart d (SmoothBallMultiplier.multiply b r κ hκ A),
    NormalizedOneFormMetricOperator.weightedPull_chart d A,hm,ae_restrict_mem w.open_patch.measurableSet]
    with y hp hq hm hy
  rw [NonlinearChartMeasure.point_eq _ (w.patch_source hy)] at hm
  rw [hp,hq,hm,hOne (w.chart y) ⟨y,hy,rfl⟩,one_smul]

end
end YangMillsUniqueness.Geometry.NormalizedCutoffForcing

namespace YangMillsUniqueness.Gauge.FixedOrthogonalCutoff
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {b : Domain} {r : ℝ} (κ : Domain → ℝ) (hκ : Continuous κ)
  (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r)))
  (hS : ∀ᵐ x ∂domainMeasure (ball b r),S x*MatrixFiber.transpose (S x)=1)

theorem multiply_coefficient (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) :
    SmoothBallMultiplier.multiply b r κ hκ (FixedOrthogonalConjugation.coefficient S hS A)=
      FixedOrthogonalConjugation.coefficient S hS (SmoothBallMultiplier.multiply b r κ hκ A) := by
  apply Lp.ext
  filter_upwards [SmoothBallMultiplier.multiply_ae b r κ hκ (FixedOrthogonalConjugation.coefficient S hS A),
    FixedOrthogonalConjugation.coefficient_ae S hS A,
    FixedOrthogonalConjugation.coefficient_ae S hS (SmoothBallMultiplier.multiply b r κ hκ A),
    SmoothBallMultiplier.multiply_ae b r κ hκ A] with x hm ha hb hq
  rw [hm,ha,hb,hq]
  ext j
  simp only [GaugeForcing.action_apply,PiLp.smul_apply,mul_smul_comm,smul_mul_assoc]

theorem norm_multiply_coefficient (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) :
    ‖SmoothBallMultiplier.multiply b r κ hκ (FixedOrthogonalConjugation.coefficient S hS A)‖=
      ‖SmoothBallMultiplier.multiply b r κ hκ A‖ := by
  rw [multiply_coefficient,FixedOrthogonalConjugation.norm_coefficient]

end
end YangMillsUniqueness.Gauge.FixedOrthogonalCutoff

namespace YangMillsUniqueness.Geometry.NormalizedCutoffForcing
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p q : M} {b : Domain} {r : ℝ} (d : NormalizedChartTransitionWindow.Data p q b r)
  (κ : Domain → ℝ) (hκ : Continuous κ)
  (hOne : ∀ x∈(NormalizedChartTransitionWindow.window d).toWindow.image,κ x=1)
  (S : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r)))
  (hS : ∀ᵐ x ∂domainMeasure (ball b r),S x*MatrixFiber.transpose (S x)=1)

include hOne in
 theorem norm_weightedPull_coefficient_le (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) :
    ‖NormalizedOneFormMetricOperator.weightedPull d (FixedOrthogonalConjugation.coefficient S hS A)‖≤
      ‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) d‖*‖SmoothBallMultiplier.multiply b r κ hκ A‖ := by
  have he := weightedPull_multiply d κ hκ hOne (FixedOrthogonalConjugation.coefficient S hS A)
  rw [←he]
  exact ((NormalizedOneFormMetricOperator.weightedPull d).le_opNorm _).trans_eq
    (congrArg (fun z : ℝ => ‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) d‖*z)
      (FixedOrthogonalCutoff.norm_multiply_coefficient κ hκ S hS A))

end
end YangMillsUniqueness.Geometry.NormalizedCutoffForcing

namespace YangMillsUniqueness.Geometry.GeometricNormalizedCutoffForcing
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
private theorem scalar_energy_bound {E C V q L n : ℝ} (hq : 0≤q)
    (hE : E≤8*q^2+C*V) (hQ : q≤L*n) : E≤(8*L^2)*n^2+C*V := by
  have h := pow_le_pow_left₀ hq hQ 2
  nlinarith

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (O : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
  {q : M} (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU u t)) (hr : 0<r)
variable (κ : Domain → ℝ) (hκ : Continuous κ)

 theorem norm_forcing_le
    (hOne : ∀ x∈(NormalizedChartTransitionWindow.window (NormalizedInteriorTransitionWindow.inner d)).toWindow.image,κ x=1)
    (t : ℝ) : ‖GeometricNormalizedForcing.value G c i hBU u O d t‖≤
      ‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) (NormalizedInteriorTransitionWindow.inner d)‖*
        ‖SmoothBallMultiplier.multiply b r κ hκ (GeometricPhysicalBallPath.velocity G c i hBU u t)‖ := by
  unfold GeometricNormalizedForcing.value GeometricTemporalBallFields.forcing
  exact NormalizedCutoffForcing.norm_weightedPull_coefficient_le (NormalizedInteriorTransitionWindow.inner d) κ hκ hOne
    (GeometricTemporalBallFields.nodeAt G c i hBU u O t).gauge.val
    (GeometricTemporalBallFields.nodeAt G c i hBU u O t).orthogonal.property
    (GeometricPhysicalBallPath.velocity G c i hBU u t)

theorem compact_divergence_energy_le {δ : ℝ} (s' : NormalizedTwoFormFluxSmallness.SmallBall q δ)
    {χ' : Domain → ℝ} (hχ' : ContDiff ℝ (⊤ : ℕ∞) χ') (hsχ' : HasCompactSupport χ')
    (hχU' : tsupport χ'⊆(NormalizedChartTransitionWindow.window d).U)
    (hbχ' : ∀ x∈(NormalizedChartTransitionWindow.window d).U,‖χ' x‖≤1)
    {L : ℝ} (hL : 0≤L) (hdχ' : ∀ x∈(NormalizedChartTransitionWindow.window d).U,‖WeakCutoff.scalarGradient χ' x‖≤L)
    (hχS' : tsupport χ'⊆ball (0 : Domain) (s'.radius/4)) (t : ℝ) :
    (∑ l : Fin 4,‖ConstructedNormalizedCompactHodge.divergence O hpositive hr d s' hχ' hsχ' hχU' hbχ' hL hdχ' t l‖^2)≤
      8*‖ConstructedNormalizedCovariantFlux.divergence O hpositive hr d t‖^2+
      NormalizedDifferenceFluxOperators.curvatureConstant (rank := rank) d (L := L)*
        (∑ j : Fin 4,∑ k : Fin 4,‖ConstructedNormalizedCurvatureFlux.curvature O d t j k‖^2) := by
  simp_rw [ConstructedNormalizedCompactHodge.divergence_eq O hpositive hr d s' hχ' hsχ' hχU' hbχ' hL hdχ' hχS']
  simpa only [Fintype.sum_prod_type] using
    NormalizedDifferenceFluxOperators.energy_le d hχ' hbχ' hL hdχ'
      (ConstructedNormalizedCovariantFlux.divergence O hpositive hr d t)
      (ConstructedNormalizedCurvatureFlux.curvature O d t)

theorem compact_divergence_energy_le_ae
    (hOne' : ∀ x∈(NormalizedChartTransitionWindow.window (NormalizedInteriorTransitionWindow.inner d)).toWindow.image,κ x=1)
    {δ : ℝ} (s' : NormalizedTwoFormFluxSmallness.SmallBall q δ)
    {χ' : Domain → ℝ} (hχ' : ContDiff ℝ (⊤ : ℕ∞) χ') (hsχ' : HasCompactSupport χ')
    (hχU' : tsupport χ'⊆(NormalizedChartTransitionWindow.window (NormalizedInteriorTransitionWindow.inner d)).U)
    (hbχ' : ∀ x∈(NormalizedChartTransitionWindow.window (NormalizedInteriorTransitionWindow.inner d)).U,‖χ' x‖≤1)
    {L : ℝ} (hL : 0≤L)
    (hdχ' : ∀ x∈(NormalizedChartTransitionWindow.window (NormalizedInteriorTransitionWindow.inner d)).U,‖WeakCutoff.scalarGradient χ' x‖≤L)
    (hχS' : tsupport χ'⊆ball (0 : Domain) (s'.radius/4)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (∑ l : Fin 4,‖ConstructedNormalizedCompactHodge.divergence O hpositive hr
        (NormalizedInteriorTransitionWindow.inner d) s' hχ' hsχ' hχU' hbχ' hL hdχ' t l‖^2)≤
        (8*‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) (NormalizedInteriorTransitionWindow.inner d)‖^2)*
          ‖SmoothBallMultiplier.multiply b r κ hκ (GeometricPhysicalBallPath.velocity G c i hBU u t)‖^2+
        NormalizedDifferenceFluxOperators.curvatureConstant (rank := rank) (NormalizedInteriorTransitionWindow.inner d) (L := L)*
          (∑ j : Fin 4,∑ k : Fin 4,‖ConstructedNormalizedCurvatureFlux.curvature O (NormalizedInteriorTransitionWindow.inner d) t j k‖^2) := by
  filter_upwards [GeometricNormalizedFluxForcing.ae_weighted_forcing_eq_divergence G c i hBU u O d hpositive hr]
    with t hID
  have hE := compact_divergence_energy_le G c i hBU u O (NormalizedInteriorTransitionWindow.inner d)
    hpositive hr s' hχ' hsχ' hχU' hbχ' hL hdχ' hχS' t
  have hQ := (congrArg norm hID).symm.trans_le (norm_forcing_le G c i hBU u O d κ hκ hOne' t)
  exact scalar_energy_bound (norm_nonneg _) hE hQ

section WorkingCutoff
local notation "e₀" => NormalizedInteriorTransitionWindow.inner d
local notation "s₀" => NormalizedTwoFormPrincipalHodge.workingBall q
local notation "χ₀" => NormalizedHodgeCutoff.cutoff e₀ s₀
local notation "L₀" => NormalizedHodgeCutoff.derivativeBound e₀ s₀
local notation "hb₀" => (fun x _ => NormalizedHodgeCutoff.norm_le_one e₀ s₀ x)
local notation "hL₀" => NormalizedHodgeCutoff.derivativeBound_nonneg e₀ s₀
local notation "hd₀" => (fun x _ => NormalizedHodgeCutoff.derivative_le e₀ s₀ x)
local notation "hU₀" => NormalizedHodgeCutoff.support_window e₀ s₀

 theorem working_divergence_energy_le_ae
    (hOne' : ∀ x∈(NormalizedChartTransitionWindow.window e₀).toWindow.image,κ x=1) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ConstructedNormalizedCompactHodge.divergenceEnergy O hpositive hr e₀ s₀
        (χ₀).contDiff (χ₀).hasCompactSupport hU₀ hb₀ hL₀ hd₀ t≤
        (8*‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) e₀‖^2)*
          ‖SmoothBallMultiplier.multiply b r κ hκ (GeometricPhysicalBallPath.velocity G c i hBU u t)‖^2+
        NormalizedDifferenceFluxOperators.curvatureConstant (rank := rank) e₀ (L := L₀)*
          (∑ j : Fin 4,∑ k : Fin 4,‖ConstructedNormalizedCurvatureFlux.curvature O e₀ t j k‖^2) :=
    compact_divergence_energy_le_ae G c i hBU u O d hpositive hr κ hκ hOne' s₀ (χ₀).contDiff
      (χ₀).hasCompactSupport hU₀ hb₀ hL₀ hd₀ (NormalizedHodgeCutoff.support_metric e₀ s₀)
end WorkingCutoff

local notation "d₀" => NormalizedSmallHodgeWindow.window O d (1/64 : ℝ)
local notation "e" => NormalizedInteriorTransitionWindow.inner d₀
local notation "s" => NormalizedTwoFormPrincipalHodge.workingBall q
local notation "χ" => NormalizedHodgeCutoff.cutoff e s
local notation "hUχ" => NormalizedHodgeCutoff.support_window e s
local notation "hbχ" => (fun x _ => NormalizedHodgeCutoff.norm_le_one e s x)
local notation "hLχ" => NormalizedHodgeCutoff.derivativeBound_nonneg e s
local notation "hdχ" => (fun x _ => NormalizedHodgeCutoff.derivative_le e s x)
local notation "Lχ" => NormalizedHodgeCutoff.derivativeBound e s
variable (hOne : ∀ x∈(NormalizedChartTransitionWindow.window (NormalizedInteriorTransitionWindow.inner d)).toWindow.image,κ x=1)

theorem selected_divergence_eq (t : ℝ) :
    NormalizedSmallHodgeWindow.divergenceEnergy O d hpositive hr t=
      ConstructedNormalizedCompactHodge.divergenceEnergy O hpositive hr e s
        (χ).contDiff (χ).hasCompactSupport hUχ hbχ hLχ hdχ t := rfl

theorem selected_value_eq (t : ℝ) : NormalizedSmallHodgeWindow.valueEnergy O d t=
    ∑ j : Fin 4,∑ k : Fin 4,‖ConstructedNormalizedCurvatureFlux.curvature O e t j k‖^2 := rfl

include hOne in
theorem divergence_energy_le_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    NormalizedSmallHodgeWindow.divergenceEnergy O d hpositive hr t≤
      (8*‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) e‖^2)*
        ‖SmoothBallMultiplier.multiply b r κ hκ (GeometricPhysicalBallPath.velocity G c i hBU u t)‖^2+
      NormalizedDifferenceFluxOperators.curvatureConstant (rank := rank) e (L := Lχ)*
        NormalizedSmallHodgeWindow.valueEnergy O d t := by
  have hRadius : (e).radius≤(NormalizedInteriorTransitionWindow.inner d).radius := by
    change (d₀).radius/2≤d.radius/2
    exact div_le_div_of_nonneg_right (NormalizedSmallHodgeWindow.window_radius O d (1/64 : ℝ)).le (by norm_num)
  have h := working_divergence_energy_le_ae (rank := rank) (M := M) (ι := ι)
    (b := b) (r := r) (T := T) (z := z) (hT := hT) (P₀ := P₀) (q := q)
    G c i hBU u O d₀ hpositive hr κ hκ
    (fun x hx => hOne x (NormalizedWindowRefinement.image_subset e (NormalizedInteriorTransitionWindow.inner d) hRadius hx))
  filter_upwards [h] with t ht
  rw [selected_divergence_eq G c i hBU u O d hpositive hr,selected_value_eq G c i hBU u O d]
  exact ht

end
end YangMillsUniqueness.Geometry.GeometricNormalizedCutoffForcing
