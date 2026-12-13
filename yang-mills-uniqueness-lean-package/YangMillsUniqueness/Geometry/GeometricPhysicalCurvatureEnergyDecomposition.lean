import YangMillsUniqueness.Analysis.ConstructedCurvatureRateDecomposition
import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureDifferenceEnergyLocal

/-! Actual two-flow local curvature energy split into transformed
forcing, temporal-generator and connection-perturbation contributions.
All three pairings are genuinely integrable for the SAME derived H1
time class. This is not yet the parabolic dissipation/absorption step. -/
namespace YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureEnergyDecomposition
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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
  have hi := integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hs he)
  exact hi.trans ((integral_add ((hf.mono_set hs).add (hg.mono_set hs)) (hh.mono_set hs)).trans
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

def forcingPair (j k : Fin 4) (t : ℝ) : ℝ := ConstructedCurvatureRateDecomposition.forcing U V κ j k t (P j k t)
def generatorPair (j k : Fin 4) (t : ℝ) : ℝ := ConstructedCurvatureRateDecomposition.generator U V κ j k t (P j k t)
def errorPair (j k : Fin 4) (t : ℝ) : ℝ := ConstructedCurvatureRateDecomposition.error U V κ j k t (P j k t)

theorem integrable_forcingPair (j k : Fin 4) :
    IntegrableOn (forcingPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k) (Icc 0 T) :=
  integrable_pair (Q j k) (ConstructedCurvatureRateDecomposition.forcingClass U V κ j k) _ _
    (GeometricPhysicalCurvatureDifferenceLocal.spaceTimeClass_ae G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k)
    (ConstructedCurvatureRateDecomposition.forcingClass_ae U V κ j k)

theorem integrable_generatorPair (j k : Fin 4) :
    IntegrableOn (generatorPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k) (Icc 0 T) :=
  integrable_pair (Q j k) (ConstructedCurvatureRateDecomposition.generatorClass U V κ j k) _ _
    (GeometricPhysicalCurvatureDifferenceLocal.spaceTimeClass_ae G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k)
    (ConstructedCurvatureRateDecomposition.generatorClass_ae U V κ j k)

theorem integrable_errorPair (j k : Fin 4) :
    IntegrableOn (errorPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k) (Icc 0 T) :=
  integrable_pair (Q j k) (ConstructedCurvatureRateDecomposition.errorClass U V κ j k) _ _
    (GeometricPhysicalCurvatureDifferenceLocal.spaceTimeClass_ae G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k)
    (ConstructedCurvatureRateDecomposition.errorClass_ae U V κ j k)

theorem rate_pair_split (j k : Fin 4) : (fun t => raw j k t (P j k t)) =ᵐ[
    volume.restrict (Icc (0 : ℝ) T)] fun t =>
      forcingPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k t+
      generatorPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k t+
      errorPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k t := by
  filter_upwards [ConstructedCurvatureRateDecomposition.rate_split U V κ
    (GeometricPhysicalCurvatureH1Local.cutoff_support_ball G c i hBU u U d φ hφU) j k] with t ht
  have he := congrArg (fun L : StrongDual ℝ (GlobalSobolevGraph.Space rank) => L (P j k t)) ht
  simpa only [GeometricPhysicalCurvatureDifferenceLocal.rate,
    GeometricPhysicalCurvatureEnergyLocal.rate,forcingPair,
    generatorPair,errorPair,sub_apply,add_apply] using he

theorem energy_zero_initial_split (j k : Fin 4) {t : ℝ} (ht : t∈Icc 0 T) :
    ‖C j k t‖^2=2*((∫ a in Icc 0 t,forcingPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k a)+
      (∫ a in Icc 0 t,generatorPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k a)+
      ∫ a in Icc 0 t,errorPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k a) :=
  (GeometricPhysicalCurvatureDifferenceEnergyLocal.energy_zero_initial G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k ht).trans
    (congrArg (fun x : ℝ => 2*x) (prefix_integral_three _ _ _ _
      (integrable_forcingPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k)
      (integrable_generatorPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k)
      (integrable_errorPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k)
      (rate_pair_split G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k) ht))

theorem norm_errorPair_le (j k : Fin 4) (t : ℝ) :
    ‖errorPair G c i hBU u v U V d φ hφU hφV hpositiveU hpositiveV hr j k t‖≤
      4*(SmoothBallSobolev.smoothConstant : ℝ)*‖GlobalSobolevScalarOperator.operator (rank := rank) κ‖*
        ‖ConstructedNativeCurvatureDualTime.connection U t-ConstructedNativeCurvatureDualTime.connection V t‖*
        ‖V.temporal.velocity t‖*‖P j k t‖ :=
  ((ConstructedCurvatureRateDecomposition.error U V κ j k t).le_opNorm (P j k t)).trans
    (mul_le_mul_of_nonneg_right (ConstructedCurvatureRateDecomposition.norm_error_le U V κ j k t) (norm_nonneg _))

end
end YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureEnergyDecomposition
