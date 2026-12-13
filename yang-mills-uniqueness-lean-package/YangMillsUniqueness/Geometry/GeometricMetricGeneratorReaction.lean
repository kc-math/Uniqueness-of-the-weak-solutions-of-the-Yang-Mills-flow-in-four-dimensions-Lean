import YangMillsUniqueness.Geometry.MetricGeneratorPairing
import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureMetricRateSplit
import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureGeneratorEnergy

/-! The full metric generator rate of the SAME actual physical
curvature-difference energy is a genuine integral involving only the
second curvature and generator difference. Actual weighted H1 tests,
all cross indices and the ordered factor one-half are retained. -/
namespace YangMillsUniqueness.Geometry.GeometricMetricGeneratorReaction
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem half_symmetric_sum {J H : Type*} [Fintype J]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (B : J → J → H →L[ℝ] H)
    (hB : ∀ i j,B i j=B j i) (L : J → StrongDual ℝ H) (Z : J → H) :
    (1/2 : ℝ)*(∑ i,∑ j,(L i (B i j (Z j))+L j (B i j (Z i))))=
      ∑ i,∑ j,L i (B i j (Z j)) := by
  have he : (∑ i,∑ j,L j (B i j (Z i)))=∑ i,∑ j,L i (B i j (Z j)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun B : H →L[ℝ] H => L i (B (Z j))) (hB j i)
  simp only [Finset.sum_add_distrib]
  rw [he]
  ring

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
local notation "hχB" => GeometricPhysicalCurvatureH1Local.cutoff_support_ball G c i hBU u U d χ hχU
local notation "hη" => GeometricPhysicalCurvatureMetricEnergy.outer_target G c i hBU u v U V d
local notation "P" => GeometricPhysicalCurvatureDifferenceLocal.path G c i hBU u v U V d χ hχU hχV hpositiveU hpositiveV hr
local notation "B" => GeometricPhysicalCurvatureMetricEnergy.test G c i hBU u v U V d
local notation "F₁" => fun (j k : Fin 4) (t : ℝ) => CurvatureScalarTestForms.tensorCoefficient b r j k
  (ConstructedCurvatureTestTimePrimitive.curvature U t)
local notation "F₂" => fun (j k : Fin 4) (t : ℝ) => CurvatureScalarTestForms.tensorCoefficient b r j k
  (ConstructedCurvatureTestTimePrimitive.curvature V t)
local notation "κ" => BumpScalarProductData.data χ
local notation "p" => CompactBundleCover.centers i
local notation "μ" => domainMeasure (ball b r)
local notation "ν" => volume.restrict (Icc (0 : ℝ) T)

def component (α β : Pair) (t : ℝ) : ℝ := ∫ x,MetricGeneratorPairing.reactionComponent p b r χ η hη
  (fun j k => F₁ j k t) (fun j k => F₂ j k t) (U.temporal.critical t) (V.temporal.critical t) α β x ∂μ

def reaction (t : ℝ) : ℝ := ∫ x,MetricGeneratorPairing.reaction p b r χ η hη
  (fun j k => F₁ j k t) (fun j k => F₂ j k t) (U.temporal.critical t) (V.temporal.critical t) x ∂μ

theorem generator_rate_eq_sum (t : ℝ) :
    GeometricPhysicalCurvatureMetricRateSplit.generatorRate G c i hBU u v U V d hpositiveU hpositiveV hr t=
      ∑ α : Pair,∑ β : Pair,MetricGeneratorPairing.pairing p b r χ η hχB hη
        (fun j k => F₁ j k t) (fun j k => F₂ j k t) (U.temporal.critical t) (V.temporal.critical t)
        (fun j k => P j k t) α β := by
  have hB (α β : Pair) : B α β=B β α := by
    apply ContinuousLinearMap.ext
    intro z
    exact MetricCurvatureEnergyTest.operator_transpose η hη α.1 α.2 β.1 β.2 z
  exact half_symmetric_sum B hB
    (fun α : Pair => ConstructedCurvatureCommutatorDifference.commutator U V κ hχB α.1 α.2 t)
    (fun α : Pair => P α.1 α.2 t)

include hpositiveU hpositiveV hr in
theorem component_spatial_integrable {t : ℝ} (ht : t∈Ioc 0 T) (α β : Pair) :
    Integrable (MetricGeneratorPairing.reactionComponent p b r χ η hη
      (fun j k => F₁ j k t) (fun j k => F₂ j k t) (U.temporal.critical t) (V.temporal.critical t) α β) μ :=
  MetricGeneratorPairing.reaction_component_integrable p b r χ η hχB hη _ _ _ _ (fun j k => P j k t)
    (fun j k => GeometricPhysicalCurvatureGeneratorEnergy.value_path_native G c i hBU u v U V d χ hχU hχV
      hpositiveU hpositiveV hr ht j k) α β

include hpositiveU hpositiveV hr in
theorem reaction_eq_sum {t : ℝ} (ht : t∈Ioc 0 T) : reaction G c i hBU u v U V d t=
    ∑ α : Pair,∑ β : Pair,component G c i hBU u v U V d α β t := by
  change (∫ x,∑ α : Pair,∑ β : Pair,MetricGeneratorPairing.reactionComponent p b r χ η hη
    (fun j k => F₁ j k t) (fun j k => F₂ j k t) (U.temporal.critical t) (V.temporal.critical t) α β x ∂μ)=_
  rw [integral_finsetSum Finset.univ (fun α _ => integrable_finsetSum Finset.univ
    (fun β _ => component_spatial_integrable G c i hBU u v U V d hpositiveU hpositiveV hr ht α β))]
  exact Finset.sum_congr rfl (fun α _ => integral_finsetSum Finset.univ
    (fun β _ => component_spatial_integrable G c i hBU u v U V d hpositiveU hpositiveV hr ht α β))

theorem generator_reaction_ae :
    GeometricPhysicalCurvatureMetricRateSplit.generatorRate G c i hBU u v U V d hpositiveU hpositiveV hr =ᵐ[ν]
      reaction G c i hBU u v U V d := by
  have he : GeometricPhysicalCurvatureMetricRateSplit.generatorRate G c i hBU u v U V d hpositiveU hpositiveV hr =ᵐ[
      volume.restrict (Ioo (0 : ℝ) T)] reaction G c i hBU u v U V d := by
    filter_upwards [U.critical_mem_lie,self_mem_ae_restrict measurableSet_Ioo] with t hLie ht
    exact (generator_rate_eq_sum G c i hBU u v U V d hpositiveU hpositiveV hr t).trans
      (MetricGeneratorPairing.sum_pairing_eq_reaction p b r χ η hχB hη _ _ _ _ (fun j k => P j k t)
        (fun j k => GeometricPhysicalCurvatureGeneratorEnergy.value_path_native G c i hBU u v U V d χ hχU hχV
          hpositiveU hpositiveV hr ⟨ht.1,ht.2.le⟩ j k) (hLie.mono (fun _ hx => G.lie_skew hx)))
  exact transfer_ae (Measure.restrict_congr_set Ioo_ae_eq_Icc) he

include hpositiveU hpositiveV hr in
theorem reaction_integrable : IntegrableOn (reaction G c i hBU u v U V d) (Icc 0 T) :=
  (GeometricPhysicalCurvatureMetricRateSplit.generatorRate_integrable G c i hBU u v U V d hpositiveU hpositiveV hr).congr
    (generator_reaction_ae G c i hBU u v U V d hpositiveU hpositiveV hr)

theorem reaction_eq_raw_integral (t : ℝ) : reaction G c i hBU u v U V d t=
    ∫ x,χ x^2*MetricCurvatureGeneratorAlgebra.weighted
      (fun α β : Pair => MetricCurvatureFluxCoefficients.coefficient p α.1 α.2 β.1 β.2 x)
      (fun α : Pair => ⁅F₂ α.1 α.2 t x,U.temporal.critical t x-V.temporal.critical t x⁆)
      (fun β : Pair => F₁ β.1 β.2 t x-F₂ β.1 β.2 t x) ∂μ :=
  integral_congr_ae (Eventually.of_forall (fun x => MetricGeneratorPairing.reaction_eq_raw p b r χ η hη
    (fun x hx => GeometricNestedCurvatureCutoff.one_on_energy_support G c i hBU u v U V d (x := x) hx) _ _ _ _ x))

theorem energy_zero_initial_reaction {t : ℝ} (ht : t∈Icc 0 T) :
    GeometricPhysicalCurvatureMetricEnergy.energy G c i hBU u v U V d t=
      (∫ a in Icc 0 t,GeometricPhysicalCurvatureMetricRateSplit.signedForcing G c i hBU u v U V d hpositiveV hr a)+
      (∫ a in Icc 0 t,GeometricPhysicalCurvatureMetricRateSplit.errorRate G c i hBU u v U V d hpositiveU hpositiveV hr a)+
        ∫ a in Icc 0 t,reaction G c i hBU u v U V d a := by
  rw [GeometricPhysicalCurvatureMetricRateSplit.energy_zero_initial_signed G c i hBU u v U V d hpositiveU hpositiveV hr ht]
  exact congrArg (fun x : ℝ =>
    (∫ a in Icc 0 t,GeometricPhysicalCurvatureMetricRateSplit.signedForcing G c i hBU u v U V d hpositiveV hr a)+
    (∫ a in Icc 0 t,GeometricPhysicalCurvatureMetricRateSplit.errorRate G c i hBU u v U V d hpositiveU hpositiveV hr a)+x)
    (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht.2)
      (generator_reaction_ae G c i hBU u v U V d hpositiveU hpositiveV hr)))

end
end YangMillsUniqueness.Geometry.GeometricMetricGeneratorReaction
