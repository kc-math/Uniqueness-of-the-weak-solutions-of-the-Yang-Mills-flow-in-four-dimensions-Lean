import YangMillsUniqueness.Geometry.GeometricMetricGeneratorReaction
import YangMillsUniqueness.Geometry.GeometricMetricCurvatureComponentNorm
import YangMillsUniqueness.Geometry.GeometricCurvatureGeneratorResidual
import YangMillsUniqueness.Spatial.WeightedGeneratorReactionEstimate
import YangMillsUniqueness.Analysis.FiniteReactionAbsorption

/-! The actual full-metric generator reaction has an arbitrarily small
multiple of the SAME generator-gradient energy plus an actual L1
coefficient times the SAME intrinsic curvature energy. Every norm,
weight bound and time class is constructed from the two outputs. -/
namespace YangMillsUniqueness.Geometry.GeometricMetricGeneratorEstimate
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
private theorem transfer_eventually {μ ν : Measure ℝ} {P : ℝ → Prop}
    (hμ : μ=ν) (h : ∀ᵐ t ∂μ,P t) : ∀ᵐ t ∂ν,P t := by cases hμ;exact h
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
  (hpositiveU : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hpositiveV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU v t))
  (hr : 0<r)



abbrev Pair := Fin 4×Fin 4
local notation "χ" => GeometricCommonPhysicalCurvatureCutoff.cutoff G c i hBU u v U V d
local notation "η" => GeometricNestedCurvatureCutoff.outer G c i hBU u v U V d
local notation "hχU" => GeometricCommonPhysicalCurvatureCutoff.support_left G c i hBU u v U V d
local notation "hχV" => GeometricCommonPhysicalCurvatureCutoff.support_right G c i hBU u v U V d
local notation "hη" => GeometricPhysicalCurvatureMetricEnergy.outer_target G c i hBU u v U V d
local notation "C" => GeometricPhysicalCurvatureDifferenceLocal.curvature G c i hBU u v U V χ
local notation "F₁" => fun (j k : Fin 4) (t : ℝ) => CurvatureScalarTestForms.tensorCoefficient b r j k
  (ConstructedCurvatureTestTimePrimitive.curvature U t)
local notation "F₂" => fun (j k : Fin 4) (t : ℝ) => CurvatureScalarTestForms.tensorCoefficient b r j k
  (ConstructedCurvatureTestTimePrimitive.curvature V t)
local notation "K" => GeometricCurvatureGeneratorResidual.curvatureFour G c i hBU u v U V d hpositiveV hr
local notation "W" => MetricGeneratorPairing.weight (CompactBundleCover.centers i) η hη
local notation "c₀" => GeometricMetricCurvatureComponentNorm.coercivity G c i hBU
local notation "c₀pos" => GeometricMetricCurvatureComponentNorm.coercivity_pos G c i hBU
local notation "E" => GeometricPhysicalCurvatureMetricEnergy.energy G c i hBU u v U V d
local notation "R" => GeometricMetricGeneratorReaction.reaction G c i hBU u v U V d
local notation "ν" => volume.restrict (Icc (0 : ℝ) T)

def weightBound : ℝ := ∑ α : Pair,∑ β : Pair,(W α β).scalar.bound

theorem weightBound_nonneg : 0≤weightBound G c i hBU u v U V d :=
  Finset.sum_nonneg (fun α _ => Finset.sum_nonneg (fun β _ => (W α β).scalar.nonneg))

theorem weight_le_bound (α β : Pair) : (W α β).scalar.bound≤weightBound G c i hBU u v U V d :=
  (Finset.single_le_sum (fun j _ => (W α j).scalar.nonneg) (Finset.mem_univ β)).trans
    (Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun k _ => (W j k).scalar.nonneg)) (Finset.mem_univ α))

def coefficient (t : ℝ) : ℝ := ∑ α : Pair,GeometricCurvatureGeneratorResidual.coefficient G c i hBU u v U V d hpositiveV hr α.1 α.2 t

def comparisonConstant : ℝ := ((Fintype.card Pair : ℝ)^2*
  (weightBound G c i hBU u v U V d*(17*(SmoothBallSobolev.smoothConstant : ℝ)))^2)/c₀

theorem comparisonConstant_nonneg : 0≤comparisonConstant G c i hBU u v U V d := by
  unfold comparisonConstant
  have hc := c₀pos
  positivity

theorem coefficient_nonneg (t : ℝ) : 0≤coefficient G c i hBU u v U V d hpositiveV hr t :=
  Finset.sum_nonneg (fun α _ => GeometricCurvatureGeneratorResidual.coefficient_nonneg G c i hBU u v U V d hpositiveV hr α.1 α.2 t)

theorem coefficient_integrable : IntegrableOn (coefficient G c i hBU u v U V d hpositiveV hr) (Icc 0 T) :=
  integrable_finsetSum Finset.univ (fun (α : Pair) _ =>
    GeometricCurvatureGeneratorResidual.coefficient_integrable G c i hBU u v U V d hpositiveV hr α.1 α.2)

include hpositiveU hpositiveV hr in
theorem component_norm_le {t : ℝ} (ht : t∈Ioc 0 T) (α β : Pair) :
    ‖GeometricMetricGeneratorReaction.component G c i hBU u v U V d α β t‖≤
      2*(W α β).scalar.bound*‖K α.1 α.2 t‖*‖U.temporal.critical t-V.temporal.critical t‖*‖C β.1 β.2 t‖ := by
  let Y := NativeSobolevCritical.two (rank := rank) b r (C β.1 β.2 t)
  have hY : Y =ᵐ[domainMeasure (ball b r)] fun x => χ x • (F₁ β.1 β.2 t x-F₂ β.1 β.2 t x) := by
    have hp := GeometricPhysicalCurvatureGeneratorEnergy.value_path_native G c i hBU u v U V d χ hχU hχV
      hpositiveU hpositiveV hr ht β.1 β.2
    rw [GeometricPhysicalCurvatureDifferenceLocal.value_path G c i hBU u v U V d χ hχU hχV
      hpositiveU hpositiveV hr ht β.1 β.2] at hp
    exact (NativeSobolevCritical.two_ae b r (C β.1 β.2 t)).trans hp
  have hb := WeightedGeneratorReactionEstimate.norm_integral_le b r χ (W α β) (F₂ α.1 α.2 t) Y
    (K α.1 α.2 t) (U.temporal.critical t) (V.temporal.critical t)
    (fun x => F₁ β.1 β.2 t x-F₂ β.1 β.2 t x) hY
    (GeometricCurvatureGeneratorResidual.weighted_curvatureFour G c i hBU u v U V d hpositiveV hr ht α.1 α.2)
  have hw := (W α β).scalar.nonneg
  exact hb.trans (mul_le_mul_of_nonneg_left (NativeSobolevCritical.norm_two_le b r (C β.1 β.2 t)) (by positivity))

include hpositiveU hpositiveV hr in
theorem component_uniform_norm_le {t : ℝ} (ht : t∈Ioc 0 T) (α β : Pair) :
    ‖GeometricMetricGeneratorReaction.component G c i hBU u v U V d α β t‖≤
      2*weightBound G c i hBU u v U V d*‖K α.1 α.2 t‖*‖U.temporal.critical t-V.temporal.critical t‖*‖C β.1 β.2 t‖ :=
  (component_norm_le G c i hBU u v U V d hpositiveU hpositiveV hr ht α β).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (weight_le_bound G c i hBU u v U V d α β) (by norm_num)) (norm_nonneg _))
      (norm_nonneg _)) (norm_nonneg _))

include hpositiveU hpositiveV hr in
theorem reaction_young {ε : ℝ} (hε : 0<ε) : ∀ᵐ t ∂ν,‖R t‖≤
    ε*‖ConstructedGeneratorDifferenceFields.gradient U V t‖^2+
      (comparisonConstant G c i hBU u v U V d/ε)*coefficient G c i hBU u v U V d hpositiveV hr t*E t := by
  have he : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),‖R t‖≤
      ε*‖ConstructedGeneratorDifferenceFields.gradient U V t‖^2+
        (comparisonConstant G c i hBU u v U V d/ε)*coefficient G c i hBU u v U V d hpositiveV hr t*E t := by
    filter_upwards [ConstructedGeneratorDifferenceFields.critical_bound U V hr,self_mem_ae_restrict measurableSet_Ioo] with t hσ ht
    have hb := FiniteReactionAbsorption.reaction_young
      (fun α β : Pair => GeometricMetricGeneratorReaction.component G c i hBU u v U V d α β t)
      (fun α : Pair => ‖K α.1 α.2 t‖) (fun β : Pair => ‖C β.1 β.2 t‖)
      (weightBound G c i hBU u v U V d) (17*(SmoothBallSobolev.smoothConstant : ℝ))
      ‖U.temporal.critical t-V.temporal.critical t‖ ‖ConstructedGeneratorDifferenceFields.gradient U V t‖
      (weightBound_nonneg G c i hBU u v U V d) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (component_uniform_norm_le G c i hBU u v U V d hpositiveU hpositiveV hr ⟨ht.1,ht.2.le⟩) hσ hε
    rw [←GeometricMetricGeneratorReaction.reaction_eq_sum G c i hBU u v U V d hpositiveU hpositiveV hr ⟨ht.1,ht.2.le⟩] at hb
    change ‖R t‖≤ε*‖ConstructedGeneratorDifferenceFields.gradient U V t‖^2+
      (((Fintype.card Pair : ℝ)^2*(weightBound G c i hBU u v U V d*(17*(SmoothBallSobolev.smoothConstant : ℝ)))^2)/ε)*
        coefficient G c i hBU u v U V d hpositiveV hr t*GeometricMetricCurvatureComponentNorm.sumComponent G c i hBU u v U V d t at hb
    apply hb.trans
    calc
      _ ≤ ε*‖ConstructedGeneratorDifferenceFields.gradient U V t‖^2+
          (((Fintype.card Pair : ℝ)^2*(weightBound G c i hBU u v U V d*(17*(SmoothBallSobolev.smoothConstant : ℝ)))^2)/ε)*
            coefficient G c i hBU u v U V d hpositiveV hr t*(E t/c₀) := add_le_add_right
        (mul_le_mul_of_nonneg_left (GeometricMetricCurvatureComponentNorm.sum_component_le_energy G c i hBU u v U V d t)
          (mul_nonneg (by positivity) (coefficient_nonneg G c i hBU u v U V d hpositiveV hr t))) _
      _ = _ := by
        dsimp only [comparisonConstant]
        field_simp [ne_of_gt hε,ne_of_gt c₀pos]
  exact transfer_eventually (Measure.restrict_congr_set Ioo_ae_eq_Icc) he

theorem weighted_energy_integrable : IntegrableOn (fun t =>
    coefficient G c i hBU u v U V d hpositiveV hr t*E t) (Icc 0 T) :=
  (coefficient_integrable G c i hBU u v U V d hpositiveV hr).mul_continuousOn
    (GeometricMetricCurvatureComponentNorm.continuous_energy G c i hBU u v U V d).continuousOn isCompact_Icc

include hpositiveU hpositiveV hr in
theorem integrated_reaction_young {ε : ℝ} (hε : 0<ε) {t : ℝ} (ht : t∈Icc 0 T) :
    (∫ τ in Icc 0 t,‖R τ‖)≤ε*(∫ τ in Icc 0 t,‖ConstructedGeneratorDifferenceFields.gradient U V τ‖^2)+
      (comparisonConstant G c i hBU u v U V d/ε)*
        ∫ τ in Icc 0 t,coefficient G c i hBU u v U V d hpositiveV hr τ*E τ := by
  have hs : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hR := ((GeometricMetricGeneratorReaction.reaction_integrable G c i hBU u v U V d hpositiveU hpositiveV hr).mono_set hs).norm
  have hD := (GeometricCurvatureGeneratorResidual.gradient_squared_integrable G c i hBU u v U V).mono_set hs
  have hK := (weighted_energy_integrable G c i hBU u v U V d hpositiveV hr).mono_set hs
  have hp := (ae_restrict_of_ae_restrict_of_subset hs (reaction_young G c i hBU u v U V d hpositiveU hpositiveV hr hε)).mono
    (fun _ he => by simpa only [mul_assoc] using he)
  have he := integral_mono_ae hR ((hD.const_mul ε).add
    (hK.const_mul (comparisonConstant G c i hBU u v U V d/ε))) hp
  simpa only [Pi.add_apply,integral_add (hD.const_mul ε)
    (hK.const_mul (comparisonConstant G c i hBU u v U V d/ε)),integral_const_mul] using he

theorem energy_le_with_reaction_bound {ε : ℝ} (hε : 0<ε) {t : ℝ} (ht : t∈Icc 0 T) :
    E t≤(∫ τ in Icc 0 t,GeometricPhysicalCurvatureMetricRateSplit.signedForcing G c i hBU u v U V d hpositiveV hr τ)+
      (∫ τ in Icc 0 t,GeometricPhysicalCurvatureMetricRateSplit.errorRate G c i hBU u v U V d hpositiveU hpositiveV hr τ)+
      ε*(∫ τ in Icc 0 t,‖ConstructedGeneratorDifferenceFields.gradient U V τ‖^2)+
      (comparisonConstant G c i hBU u v U V d/ε)*∫ τ in Icc 0 t,
        coefficient G c i hBU u v U V d hpositiveV hr τ*E τ := by
  have hs : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hR := (GeometricMetricGeneratorReaction.reaction_integrable G c i hBU u v U V d hpositiveU hpositiveV hr).mono_set hs
  have hN : (∫ τ in Icc 0 t,R τ)≤∫ τ in Icc 0 t,‖R τ‖ :=
    integral_mono_ae hR hR.norm (Eventually.of_forall (fun τ => by simpa only [Real.norm_eq_abs] using le_abs_self (R τ)))
  have hy := integrated_reaction_young G c i hBU u v U V d hpositiveU hpositiveV hr hε ht
  have he := GeometricMetricGeneratorReaction.energy_zero_initial_reaction G c i hBU u v U V d hpositiveU hpositiveV hr ht
  linarith

end
end YangMillsUniqueness.Geometry.GeometricMetricGeneratorEstimate
