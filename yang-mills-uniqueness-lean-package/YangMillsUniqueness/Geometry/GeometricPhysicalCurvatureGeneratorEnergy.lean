import YangMillsUniqueness.Analysis.ConstructedCurvatureCommutatorDifference
import YangMillsUniqueness.Spatial.CurvatureGeneratorCancellation
import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureEnergyDecomposition

/-! The SAME actual local curvature-difference energy has only the
generator-difference reaction after skew cancellation. The forcing and
connection-error terms retain every cutoff derivative, and all three
remaining time contributions are genuinely integrable. -/
namespace YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureGeneratorEnergy
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem transfer_ae {E : Type*} {μ ν : Measure ℝ} {f g : ℝ → E}
    (hμ : μ=ν) (he : f =ᵐ[μ] g) : f =ᵐ[ν] g := by cases hμ;exact he

private theorem integrable_pair {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {T : ℝ}
    (Q : Lp V 2 (volume.restrict (Icc (0 : ℝ) T)))
    (R : Lp (StrongDual ℝ V) 2 (volume.restrict (Icc (0 : ℝ) T)))
    (q : ℝ → V) (r : ℝ → StrongDual ℝ V)
    (hQ : Q =ᵐ[volume.restrict (Icc (0 : ℝ) T)] q)
    (hR : R =ᵐ[volume.restrict (Icc (0 : ℝ) T)] r) : IntegrableOn (fun t => r t (q t)) (Icc 0 T) := by
  apply (HilbertTripleWeakEnergy.integrable_rate Q R).congr
  filter_upwards [hQ,hR] with t hq hr
  exact congrArg₂ (fun (L : StrongDual ℝ V) (z : V) => L z) hr hq

private theorem prefix_integral_three {T t : ℝ} (f g h k : ℝ → ℝ)
    (hf : IntegrableOn f (Icc 0 T)) (hg : IntegrableOn g (Icc 0 T)) (hh : IntegrableOn h (Icc 0 T))
    (he : k =ᵐ[volume.restrict (Icc (0 : ℝ) T)] fun a => f a+g a+h a) (ht : t∈Icc 0 T) :
    (∫ a in Icc 0 t,k a)=(∫ a in Icc 0 t,f a)+(∫ a in Icc 0 t,g a)+∫ a in Icc 0 t,h a := by
  have hs : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc le_rfl ht.2
  exact (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hs he)).trans
    ((integral_add ((hf.mono_set hs).add (hg.mono_set hs)) (hh.mono_set hs)).trans
      (congrArg (fun x : ℝ => x+∫ a in Icc 0 t,h a) (integral_add (hf.mono_set hs) (hg.mono_set hs))))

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
  {a : Domain} (φ : ContDiffBump a)
  (hφU : tsupport φ⊆(GeometricNormalizedNativeComponents.window G c i hBU u U d).toWindow.image)
  (hφV : tsupport φ⊆(GeometricNormalizedNativeComponents.window G c i hBU v V d).toWindow.image)
  (hpositiveU : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hpositiveV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU v t))
  (hr : 0<r)

local notation "C" => GeometricPhysicalCurvatureDifferenceLocal.curvature G c i hBU u v U V φ
local notation "Q" => GeometricPhysicalCurvatureDifferenceLocal.spaceTimeClass G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr
local notation "P" => GeometricPhysicalCurvatureDifferenceLocal.path G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr
local notation "raw" => GeometricPhysicalCurvatureDifferenceLocal.rate G c i hBU u v U V d φ hφU hφV
local notation "κ" => BumpScalarProductData.data φ
local notation "hκ" => GeometricPhysicalCurvatureH1Local.cutoff_support_ball G c i hBU u U d φ hφU
local notation "F₁" => fun (j k : Fin 4) (t : ℝ) => CurvatureScalarTestForms.tensorCoefficient b r j k
  (ConstructedCurvatureTestTimePrimitive.curvature U t)
local notation "F₂" => fun (j k : Fin 4) (t : ℝ) => CurvatureScalarTestForms.tensorCoefficient b r j k
  (ConstructedCurvatureTestTimePrimitive.curvature V t)

def forcingPair (j k : Fin 4) (t : ℝ) : ℝ := ConstructedCurvatureRateDecomposition.forcing U V κ j k t (P j k t)
def errorPair (j k : Fin 4) (t : ℝ) : ℝ := ConstructedCurvatureCommutatorDifference.error U V κ j k t (P j k t)
def commutatorPair (j k : Fin 4) (t : ℝ) : ℝ :=
  ConstructedCurvatureCommutatorDifference.commutator U V κ hκ j k t (P j k t)
def residualPair (j k : Fin 4) (t : ℝ) : ℝ :=
  ∫ x,CurvatureGeneratorCancellation.residual b r κ (F₁ j k t) (F₂ j k t)
    (U.temporal.critical t) (V.temporal.critical t) x ∂domainMeasure (ball b r)

theorem value_path_native {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    GlobalSobolevGraph.value (P j k t) =ᵐ[domainMeasure (ball b r)] fun x => φ x • (F₁ j k t x-F₂ j k t x) := by
  have hv := (GeometricPhysicalCurvatureDifferenceLocal.value_path G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr ht j k).trans
    (GeometricPhysicalCurvatureDifferenceLocal.curvature_eq_cutoff_difference G c i hBU u v U V φ j k t)
  exact CurvatureGeneratorCancellation.cutoff_test_value b r κ hκ
    (ConstructedCurvatureTestTimePrimitive.curvature U t) (ConstructedCurvatureTestTimePrimitive.curvature V t)
    (P j k t) j k hv

theorem commutator_residual_ae (j k : Fin 4) :
    commutatorPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k =ᵐ[
      volume.restrict (Icc (0 : ℝ) T)] residualPair G c i hBU u v U V φ j k := by
  have he : commutatorPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k =ᵐ[
      volume.restrict (Ioo (0 : ℝ) T)] residualPair G c i hBU u v U V φ j k := by
    filter_upwards [U.critical_mem_lie,self_mem_ae_restrict measurableSet_Ioo] with t hLie ht
    exact CurvatureGeneratorCancellation.localized_difference_eq b r κ hκ (F₁ j k t) (F₂ j k t)
      (U.temporal.critical t) (V.temporal.critical t) (P j k t)
      (value_path_native G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr ⟨ht.1,ht.2.le⟩ j k)
      (hLie.mono (fun _ hx => G.lie_skew hx))
  exact transfer_ae (Measure.restrict_congr_set Ioo_ae_eq_Icc) he

theorem integrable_forcingPair (j k : Fin 4) :
    IntegrableOn (forcingPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k) (Icc 0 T) :=
  GeometricPhysicalCurvatureEnergyDecomposition.integrable_forcingPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k

theorem integrable_errorPair (j k : Fin 4) :
    IntegrableOn (errorPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k) (Icc 0 T) :=
  integrable_pair (Q j k) (ConstructedCurvatureCommutatorDifference.errorClass U V κ j k) _ _
    (GeometricPhysicalCurvatureDifferenceLocal.spaceTimeClass_ae G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k)
    (ConstructedCurvatureCommutatorDifference.errorClass_ae U V κ j k)

theorem integrable_commutatorPair (j k : Fin 4) :
    IntegrableOn (commutatorPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k) (Icc 0 T) :=
  integrable_pair (Q j k) (ConstructedCurvatureCommutatorDifference.commutatorClass U V κ hκ hr j k) _ _
    (GeometricPhysicalCurvatureDifferenceLocal.spaceTimeClass_ae G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k)
    (ConstructedCurvatureCommutatorDifference.commutatorClass_ae U V κ hκ hr j k)

include d hφU hφV hpositiveU hpositiveV hr in
theorem integrable_residualPair (j k : Fin 4) :
    IntegrableOn (residualPair G c i hBU u v U V φ j k) (Icc 0 T) :=
  (integrable_commutatorPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k).congr
    (commutator_residual_ae G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k)

theorem rate_pair_split (j k : Fin 4) : (fun t => raw j k t (P j k t)) =ᵐ[
    volume.restrict (Icc (0 : ℝ) T)] fun t =>
      forcingPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k t+
      errorPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k t+
      residualPair G c i hBU u v U V φ j k t := by
  filter_upwards [ConstructedCurvatureCommutatorDifference.rate_split U V κ hκ hr j k,
    commutator_residual_ae G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k] with t ht hc
  have he := congrArg (fun L : StrongDual ℝ (GlobalSobolevGraph.Space rank) => L (P j k t)) ht
  simp only [sub_apply,add_apply] at he
  exact he.trans (congrArg (fun x : ℝ => forcingPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k t+
    errorPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k t+x) hc)

theorem energy_zero_initial_split (j k : Fin 4) {t : ℝ} (ht : t∈Icc 0 T) :
    ‖C j k t‖^2=2*((∫ a in Icc 0 t,forcingPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k a)+
      (∫ a in Icc 0 t,errorPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k a)+
      ∫ a in Icc 0 t,residualPair G c i hBU u v U V φ j k a) :=
  (GeometricPhysicalCurvatureDifferenceEnergyLocal.energy_zero_initial G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k ht).trans
    (congrArg (fun x : ℝ => 2*x) (prefix_integral_three _ _ _ _
      (integrable_forcingPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k)
      (integrable_errorPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k)
      (integrable_residualPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k)
      (rate_pair_split G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k) ht))

theorem norm_errorPair_le (j k : Fin 4) (t : ℝ) :
    ‖errorPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k t‖≤
      4*(SmoothBallSobolev.smoothConstant : ℝ)*‖GlobalSobolevScalarOperator.operator (rank := rank) κ‖*
        ‖ConstructedNativeCurvatureDualTime.connection U t-ConstructedNativeCurvatureDualTime.connection V t‖*
        ‖ConstructedTemporalEvolutionFields.forcing V t‖*‖P j k t‖ :=
  ((ConstructedCurvatureCommutatorDifference.error U V κ j k t).le_opNorm (P j k t)).trans
    (mul_le_mul_of_nonneg_right (ConstructedCurvatureCommutatorDifference.norm_error_le U V κ j k t) (norm_nonneg _))

end
end YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureGeneratorEnergy
