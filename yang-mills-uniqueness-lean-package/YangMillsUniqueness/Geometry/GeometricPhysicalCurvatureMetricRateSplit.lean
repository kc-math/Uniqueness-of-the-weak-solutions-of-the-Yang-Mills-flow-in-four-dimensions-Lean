import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureForcingDissipation
import YangMillsUniqueness.Analysis.ConstructedCurvatureCommutatorDifference

/-! The actual intrinsic metric curvature time rate has the signed
forcing dissipation plus the exact second-forcing connection error and
temporal-generator terms. Actual H1 and dual time classes give all
required time integrability and the zero-initial energy balance. -/
namespace YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureMetricRateSplit
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem symmetric_rate_sum {J H : Type*} [Fintype J]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (B : J → J → H →L[ℝ] H)
    (hB : ∀ i j,B i j=B j i) (L : J → StrongDual ℝ H) (Z : J → H) :
    (1/2 : ℝ)*(∑ i,∑ j,(L i (B i j (Z j))+L j (B i j (Z i))))=
      ∑ i,L i (∑ j,B j i (Z j)) := by
  have hA : (∑ i,∑ j,L i (B i j (Z j)))=∑ i,L i (∑ j,B j i (Z j)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => congrArg (fun B : H →L[ℝ] H => L i (B (Z j))) (hB i j))
  have hC : (∑ i,∑ j,L j (B i j (Z i)))=∑ i,L i (∑ j,B j i (Z j)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact (map_sum (L i) _ _).symm
  simp only [Finset.sum_add_distrib]
  rw [hA,hC]
  ring

private theorem rate_sum_add {J H : Type*} [Fintype J]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (B : J → J → H →L[ℝ] H)
    (L K : J → StrongDual ℝ H) (Z : J → H) :
    (1/2 : ℝ)*(∑ i,∑ j,((L i+K i) (B i j (Z j))+(L j+K j) (B i j (Z i))))=
      (1/2 : ℝ)*(∑ i,∑ j,(L i (B i j (Z j))+L j (B i j (Z i))))+
      (1/2 : ℝ)*(∑ i,∑ j,(K i (B i j (Z j))+K j (B i j (Z i)))) := by
  simp only [add_apply]
  have he : (∑ i,∑ j,((L i (B i j (Z j))+K i (B i j (Z j)))+
      (L j (B i j (Z i))+K j (B i j (Z i)))))=
      (∑ i,∑ j,(L i (B i j (Z j))+L j (B i j (Z i))))+
      ∑ i,∑ j,(K i (B i j (Z j))+K j (B i j (Z i))) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,mul_add]

private theorem lift_pair_integrable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : ℝ} (B : H →L[ℝ] H)
    (Q : Lp H 2 (volume.restrict (Icc (0 : ℝ) T)))
    (R : Lp (StrongDual ℝ H) 2 (volume.restrict (Icc (0 : ℝ) T)))
    (q : ℝ → H) (r : ℝ → StrongDual ℝ H)
    (hQ : Q =ᵐ[volume.restrict (Icc (0 : ℝ) T)] q)
    (hR : R =ᵐ[volume.restrict (Icc (0 : ℝ) T)] r) :
    IntegrableOn (fun t => r t (B (q t))) (Icc 0 T) := by
  apply (HilbertTripleOperatorEnergy.rate_integrable B Q R).congr
  filter_upwards [hQ,hR] with t hq hr
  exact congrArg₂ (fun (R : StrongDual ℝ H) (z : H) => R (B z)) hr hq

private theorem transfer_ae {E : Type*} {μ ν : Measure ℝ} {f g : ℝ → E}
    (hμ : μ=ν) (he : f =ᵐ[μ] g) : f =ᵐ[ν] g := by cases hμ;exact he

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
local notation "P" => GeometricPhysicalCurvatureDifferenceLocal.path G c i hBU u v U V d χ hχU hχV hpositiveU hpositiveV hr
local notation "Q" => GeometricPhysicalCurvatureDifferenceLocal.spaceTimeClass G c i hBU u v U V d χ hχU hχV hpositiveU hpositiveV hr
local notation "B" => GeometricPhysicalCurvatureMetricEnergy.test G c i hBU u v U V d
local notation "raw" => GeometricPhysicalCurvatureDifferenceLocal.rate G c i hBU u v U V d χ hχU hχV
local notation "κ" => BumpScalarProductData.data χ
local notation "hκ" => GeometricPhysicalCurvatureH1Local.cutoff_support_ball G c i hBU u U d χ hχU
local notation "ν" => volume.restrict (Icc (0 : ℝ) T)

def weightedRate (L : Fin 4 → Fin 4 → StrongDual ℝ (GlobalSobolevGraph.Space rank)) (t : ℝ) : ℝ :=
  (1/2 : ℝ)*∑ α : Pair,∑ β : Pair,
    (L α.1 α.2 (B α β (P β.1 β.2 t))+L β.1 β.2 (B α β (P α.1 α.2 t)))

theorem weightedRate_add (L K : Fin 4 → Fin 4 → StrongDual ℝ (GlobalSobolevGraph.Space rank)) (t : ℝ) :
    weightedRate G c i hBU u v U V d hpositiveU hpositiveV hr (fun j k => L j k+K j k) t=
      weightedRate G c i hBU u v U V d hpositiveU hpositiveV hr L t+
        weightedRate G c i hBU u v U V d hpositiveU hpositiveV hr K t :=
  rate_sum_add B (fun α : Pair => L α.1 α.2) (fun α : Pair => K α.1 α.2)
    (fun α : Pair => P α.1 α.2 t)


theorem weightedRate_integrable
    (L : Fin 4 → Fin 4 → ℝ → StrongDual ℝ (GlobalSobolevGraph.Space rank))
    (LC : Fin 4 → Fin 4 → Lp (StrongDual ℝ (GlobalSobolevGraph.Space rank)) 2 ν)
    (hLC : ∀ j k,LC j k =ᵐ[ν] L j k) :
    IntegrableOn (fun t => weightedRate G c i hBU u v U V d hpositiveU hpositiveV hr (fun j k => L j k t) t) (Icc 0 T) := by
  apply (integrable_finsetSum Finset.univ (fun (α : Pair) _ =>
    integrable_finsetSum Finset.univ (fun (β : Pair) _ =>
      (lift_pair_integrable (B α β) (Q β.1 β.2) (LC α.1 α.2) _ _
        (GeometricPhysicalCurvatureDifferenceLocal.spaceTimeClass_ae G c i hBU u v U V d χ hχU hχV hpositiveU hpositiveV hr β.1 β.2)
        (hLC α.1 α.2)).add
      (lift_pair_integrable (B α β) (Q α.1 α.2) (LC β.1 β.2) _ _
        (GeometricPhysicalCurvatureDifferenceLocal.spaceTimeClass_ae G c i hBU u v U V d χ hχU hχV hpositiveU hpositiveV hr α.1 α.2)
        (hLC β.1 β.2))))).const_mul (1/2)

def errorRate (t : ℝ) : ℝ := weightedRate G c i hBU u v U V d hpositiveU hpositiveV hr
  (fun j k => ConstructedCurvatureCommutatorDifference.error U V κ j k t) t

def generatorRate (t : ℝ) : ℝ := weightedRate G c i hBU u v U V d hpositiveU hpositiveV hr
  (fun j k => ConstructedCurvatureCommutatorDifference.commutator U V κ hκ j k t) t

theorem weighted_forcing_eq (t : ℝ) : weightedRate G c i hBU u v U V d hpositiveU hpositiveV hr
    (fun j k => ConstructedCurvatureRateDecomposition.forcing U V κ j k t) t=
      GeometricPhysicalCurvatureForcingDissipation.forcingRate G c i hBU u v U V d hpositiveU hpositiveV hr t := by
  have hB (α β : Pair) : B α β=B β α := by
    apply ContinuousLinearMap.ext
    intro z
    exact MetricCurvatureEnergyTest.operator_transpose η
      (GeometricPhysicalCurvatureMetricEnergy.outer_target G c i hBU u v U V d) α.1 α.2 β.1 β.2 z
  exact symmetric_rate_sum B hB
    (fun α : Pair => ConstructedCurvatureRateDecomposition.forcing U V κ α.1 α.2 t)
    (fun α : Pair => P α.1 α.2 t)

theorem forcingRate_integrable : IntegrableOn
    (GeometricPhysicalCurvatureForcingDissipation.forcingRate G c i hBU u v U V d hpositiveU hpositiveV hr) (Icc 0 T) :=
  (weightedRate_integrable G c i hBU u v U V d hpositiveU hpositiveV hr
    (ConstructedCurvatureRateDecomposition.forcing U V κ) (ConstructedCurvatureRateDecomposition.forcingClass U V κ)
    (ConstructedCurvatureRateDecomposition.forcingClass_ae U V κ)).congr (Eventually.of_forall
      (weighted_forcing_eq G c i hBU u v U V d hpositiveU hpositiveV hr))

theorem errorRate_integrable : IntegrableOn (errorRate G c i hBU u v U V d hpositiveU hpositiveV hr) (Icc 0 T) :=
  weightedRate_integrable G c i hBU u v U V d hpositiveU hpositiveV hr
    (ConstructedCurvatureCommutatorDifference.error U V κ) (ConstructedCurvatureCommutatorDifference.errorClass U V κ)
    (ConstructedCurvatureCommutatorDifference.errorClass_ae U V κ)

theorem generatorRate_integrable : IntegrableOn (generatorRate G c i hBU u v U V d hpositiveU hpositiveV hr) (Icc 0 T) :=
  weightedRate_integrable G c i hBU u v U V d hpositiveU hpositiveV hr
    (ConstructedCurvatureCommutatorDifference.commutator U V κ hκ) (ConstructedCurvatureCommutatorDifference.commutatorClass U V κ hκ hr)
    (ConstructedCurvatureCommutatorDifference.commutatorClass_ae U V κ hκ hr)

theorem ae_rate_split : GeometricPhysicalCurvatureMetricEnergy.rate G c i hBU u v U V d hpositiveU hpositiveV hr =ᵐ[ν]
    fun t => GeometricPhysicalCurvatureForcingDissipation.forcingRate G c i hBU u v U V d hpositiveU hpositiveV hr t+
      errorRate G c i hBU u v U V d hpositiveU hpositiveV hr t+generatorRate G c i hBU u v U V d hpositiveU hpositiveV hr t := by
  filter_upwards [ae_all_iff.mpr (fun j : Fin 4 => ae_all_iff.mpr (fun k : Fin 4 =>
    ConstructedCurvatureCommutatorDifference.rate_split U V κ hκ hr j k))] with t ht
  have he : (fun j k => raw j k t)=(fun j k => ConstructedCurvatureRateDecomposition.forcing U V κ j k t+
      ConstructedCurvatureCommutatorDifference.error U V κ j k t+
      ConstructedCurvatureCommutatorDifference.commutator U V κ hκ j k t) := by
    funext j k
    exact ht j k
  change weightedRate G c i hBU u v U V d hpositiveU hpositiveV hr (fun j k => raw j k t) t=_
  rw [he,weightedRate_add,weightedRate_add,weighted_forcing_eq]
  rfl

def signedForcing (t : ℝ) : ℝ :=
  -2*GeometricPhysicalCurvatureForcingDissipation.dissipation G c i hBU u v U V d t+
    2*GeometricPhysicalCurvatureForcingDissipation.connectionError G c i hBU u v U V d hpositiveV hr t-
      4*GeometricPhysicalCurvatureForcingDissipation.cutoffError G c i hBU u v U V d t

theorem forcing_signed_ae :
    GeometricPhysicalCurvatureForcingDissipation.forcingRate G c i hBU u v U V d hpositiveU hpositiveV hr =ᵐ[ν]
      signedForcing G c i hBU u v U V d hpositiveV hr :=
  transfer_ae (Measure.restrict_congr_set Ioo_ae_eq_Icc)
    (GeometricPhysicalCurvatureForcingDissipation.ae_forcing_rate_eq G c i hBU u v U V d hpositiveU hpositiveV hr)

include hpositiveU in
theorem signedForcing_integrable : IntegrableOn (signedForcing G c i hBU u v U V d hpositiveV hr) (Icc 0 T) :=
  (forcingRate_integrable G c i hBU u v U V d hpositiveU hpositiveV hr).congr
    (forcing_signed_ae G c i hBU u v U V d hpositiveU hpositiveV hr)

theorem ae_rate_signed : GeometricPhysicalCurvatureMetricEnergy.rate G c i hBU u v U V d hpositiveU hpositiveV hr =ᵐ[ν]
    fun t => signedForcing G c i hBU u v U V d hpositiveV hr t+
      errorRate G c i hBU u v U V d hpositiveU hpositiveV hr t+generatorRate G c i hBU u v U V d hpositiveU hpositiveV hr t := by
  filter_upwards [ae_rate_split G c i hBU u v U V d hpositiveU hpositiveV hr,
    forcing_signed_ae G c i hBU u v U V d hpositiveU hpositiveV hr] with t he hf
  exact he.trans (congrArg (fun x : ℝ => x+errorRate G c i hBU u v U V d hpositiveU hpositiveV hr t+
    generatorRate G c i hBU u v U V d hpositiveU hpositiveV hr t) hf)

theorem energy_zero_initial_signed {t : ℝ} (ht : t∈Icc 0 T) :
    GeometricPhysicalCurvatureMetricEnergy.energy G c i hBU u v U V d t=
      (∫ a in Icc 0 t,signedForcing G c i hBU u v U V d hpositiveV hr a)+
      (∫ a in Icc 0 t,errorRate G c i hBU u v U V d hpositiveU hpositiveV hr a)+
        ∫ a in Icc 0 t,generatorRate G c i hBU u v U V d hpositiveU hpositiveV hr a := by
  rw [GeometricPhysicalCurvatureMetricEnergy.energy_zero_initial G c i hBU u v U V d hpositiveU hpositiveV hr ht]
  have hs : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc le_rfl ht.2
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hs (ae_rate_signed G c i hBU u v U V d hpositiveU hpositiveV hr))]
  have hf := (signedForcing_integrable G c i hBU u v U V d hpositiveU hpositiveV hr).mono_set hs
  have he := (errorRate_integrable G c i hBU u v U V d hpositiveU hpositiveV hr).mono_set hs
  have hg := (generatorRate_integrable G c i hBU u v U V d hpositiveU hpositiveV hr).mono_set hs
  exact (integral_add (hf.add he) hg).trans (congrArg
    (fun x : ℝ => x+∫ a in Icc 0 t,generatorRate G c i hBU u v U V d hpositiveU hpositiveV hr a)
    (integral_add hf he))

end
end YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureMetricRateSplit
