import YangMillsUniqueness.Geometry.NormalizedDifferenceFluxOperators
import YangMillsUniqueness.Geometry.GeometricNormalizedCompactFluxTime

/-! The SAME two normalized compact metric divergences have the actual
transformed forcing DIFFERENCE and differentiated-cutoff curvature
DIFFERENCE as right side. Genuine L2/L1 time classes and quantitative
bounds are derived, without differentiating either forcing. -/
namespace YangMillsUniqueness.Geometry.GeometricNormalizedDifferenceFlux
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
  (hpositiveU : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hpositiveV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU v t))
  (hr : 0<r)



local notation "d₀" => NormalizedInteriorTransitionWindow.inner d
local notation "w" => NormalizedChartTransitionWindow.window d₀
local notation "ν" => volume.restrict (Ioo (0 : ℝ) T)

def forcingDifference (t : ℝ) : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)) :=
  ConstructedTemporalEvolutionFields.forcing U t-ConstructedTemporalEvolutionFields.forcing V t

def normalizedForcing (t : ℝ) : Lp (CoefficientFiber rank) 2 (w).sourceMeasure :=
  NormalizedOneFormMetricOperator.weightedPull d₀ (forcingDifference G c i hBU u v U V t)

theorem norm_normalizedForcing_le (t : ℝ) : ‖normalizedForcing G c i hBU u v U V d t‖≤
    ‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) d₀‖*‖forcingDifference G c i hBU u v U V t‖ :=
  (NormalizedOneFormMetricOperator.weightedPull d₀).le_opNorm _

theorem forcingDifference_memLp : MemLp (forcingDifference G c i hBU u v U V) 2 ν :=
  ((Lp.memLp (ConstructedTemporalEvolutionFields.forcing U)).sub
    (Lp.memLp (ConstructedTemporalEvolutionFields.forcing V))).mono_measure
      (Measure.restrict_mono_set volume Ioo_subset_Icc_self)

theorem normalizedForcing_memLp : MemLp (normalizedForcing G c i hBU u v U V d) 2 ν :=
  (forcingDifference_memLp G c i hBU u v U V).continuousLinearMap_comp
    (NormalizedOneFormMetricOperator.weightedPull d₀)

theorem normalizedForcing_ae : ∀ᵐ t ∂ν,normalizedForcing G c i hBU u v U V d t=
    GeometricNormalizedForcing.value G c i hBU u U d t-GeometricNormalizedForcing.value G c i hBU v V d t := by
  have hU := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
    (GeometricTemporalMetricEvolution.forcing_ae G c i hBU u U)
  have hV := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
    (GeometricTemporalMetricEvolution.forcing_ae G c i hBU v V)
  filter_upwards [hU,hV] with t hu hv
  unfold normalizedForcing forcingDifference
  rw [hu,hv,map_sub]
  rfl

def curvatureDifference (t : ℝ) : SmoothChartTwoFormH1.Fields rank 2 (w).U := fun j k =>
  ConstructedNormalizedCurvatureFlux.curvature U d₀ t j k-ConstructedNormalizedCurvatureFlux.curvature V d₀ t j k

def curvatureEnergy (t : ℝ) : ℝ := ∑ z : Fin 4×Fin 4,‖curvatureDifference G c i hBU u v U V d t z.1 z.2‖^2

theorem curvatureEnergy_integrable : Integrable (curvatureEnergy G c i hBU u v U V d) ν :=
  integrable_finsetSum Finset.univ (fun (z : Fin 4×Fin 4) _ =>
    ((GeometricNormalizedCurvatureTime.value_memLp G c i hBU u U d₀ z.1 z.2).sub
      (GeometricNormalizedCurvatureTime.value_memLp G c i hBU v V d₀ z.1 z.2)).norm.integrable_sq)

variable {χ : Domain → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hsχ : HasCompactSupport χ)
  (hχU : tsupport χ⊆(NormalizedChartTransitionWindow.window (NormalizedInteriorTransitionWindow.inner d)).U)
  (hχbound : ∀ x∈(NormalizedChartTransitionWindow.window (NormalizedInteriorTransitionWindow.inner d)).U,‖χ x‖≤1)
  {L : ℝ} (hL : 0≤L)
  (hdχ : ∀ x∈(NormalizedChartTransitionWindow.window (NormalizedInteriorTransitionWindow.inner d)).U,
    ‖WeakCutoff.scalarGradient χ x‖≤L)
  {δ : ℝ} (s : NormalizedTwoFormFluxSmallness.SmallBall q δ)
  (hχS : tsupport χ⊆ball (0 : Domain) (s.radius/4))

def compactDivergenceDifference (t : ℝ) (l : Fin 4) : Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  ConstructedNormalizedCompactHodge.divergence U hpositiveU hr d₀ s hχ hsχ hχU hχbound hL hdχ t l-
    ConstructedNormalizedCompactHodge.divergence V hpositiveV hr d₀ s hχ hsχ hχU hχbound hL hdχ t l

include hχS in
theorem compactDivergence_eq_ae : ∀ᵐ t ∂ν,∀ l,
    compactDivergenceDifference G c i hBU u v U V d hpositiveU hpositiveV hr hχ hsχ hχU hχbound hL hdχ s t l=
      NormalizedCompactFluxOperators.rightHandSide d₀ hχ hχbound hL hdχ
        (normalizedForcing G c i hBU u v U V d t) (curvatureDifference G c i hBU u v U V d t) l := by
  filter_upwards [GeometricNormalizedFluxForcing.ae_weighted_forcing_eq_divergence G c i hBU u U d hpositiveU hr,
    GeometricNormalizedFluxForcing.ae_weighted_forcing_eq_divergence G c i hBU v V d hpositiveV hr,
    normalizedForcing_ae G c i hBU u v U V d] with t hU hV hf
  intro l
  unfold compactDivergenceDifference
  rw [ConstructedNormalizedCompactHodge.divergence_eq U hpositiveU hr d₀ s hχ hsχ hχU hχbound hL hdχ hχS,
    ConstructedNormalizedCompactHodge.divergence_eq V hpositiveV hr d₀ s hχ hsχ hχU hχbound hL hdχ hχS,
    ←hU,←hV,←NormalizedDifferenceFluxOperators.rightHandSide_sub,←hf]
  rfl

include hχS in
theorem compactDivergence_memLp (l : Fin 4) :
    MemLp (fun t => compactDivergenceDifference G c i hBU u v U V d hpositiveU hpositiveV hr hχ hsχ hχU hχbound hL hdχ s t l) 2 ν :=
  (GeometricNormalizedCompactFluxTime.divergence_memLp G c i hBU u U d hχ hχbound hL hdχ hpositiveU hr s hsχ hχU hχS l).sub
    (GeometricNormalizedCompactFluxTime.divergence_memLp G c i hBU v V d hχ hχbound hL hdχ hpositiveV hr s hsχ hχU hχS l)

def divergenceEnergy (t : ℝ) : ℝ := ∑ l : Fin 4,
  ‖compactDivergenceDifference G c i hBU u v U V d hpositiveU hpositiveV hr hχ hsχ hχU hχbound hL hdχ s t l‖^2

include hχS in
theorem divergenceEnergy_integrable : Integrable
    (divergenceEnergy G c i hBU u v U V d hpositiveU hpositiveV hr hχ hsχ hχU hχbound hL hdχ s) ν :=
  integrable_finsetSum Finset.univ (fun l _ =>
    (compactDivergence_memLp G c i hBU u v U V d hpositiveU hpositiveV hr hχ hsχ hχU hχbound hL hdχ s hχS l).norm.integrable_sq)

include hχS in
theorem divergence_energy_le_ae : ∀ᵐ t ∂ν,
    divergenceEnergy G c i hBU u v U V d hpositiveU hpositiveV hr hχ hsχ hχU hχbound hL hdχ s t≤
      8*‖normalizedForcing G c i hBU u v U V d t‖^2+
        NormalizedDifferenceFluxOperators.curvatureConstant (rank := rank) d₀ (L := L)*curvatureEnergy G c i hBU u v U V d t := by
  filter_upwards [compactDivergence_eq_ae G c i hBU u v U V d hpositiveU hpositiveV hr hχ hsχ hχU hχbound hL hdχ s hχS] with t ht
  have he : (∑ l : Fin 4,‖compactDivergenceDifference G c i hBU u v U V d hpositiveU hpositiveV hr hχ hsχ hχU hχbound hL hdχ s t l‖^2)=
      ∑ l : Fin 4,‖NormalizedCompactFluxOperators.rightHandSide d₀ hχ hχbound hL hdχ
        (normalizedForcing G c i hBU u v U V d t) (curvatureDifference G c i hBU u v U V d t) l‖^2 :=
    Finset.sum_congr rfl (fun l _ => congrArg (fun x : Lp (MatrixFiber rank) 2 (volume : Measure Domain) => ‖x‖^2) (ht l))
  unfold divergenceEnergy
  rw [he]
  exact NormalizedDifferenceFluxOperators.energy_le d₀ hχ hχbound hL hdχ _ _

include hχS in
theorem divergence_native_forcing_le_ae : ∀ᵐ t ∂ν,
    divergenceEnergy G c i hBU u v U V d hpositiveU hpositiveV hr hχ hsχ hχU hχbound hL hdχ s t≤
      (8*‖NormalizedOneFormMetricOperator.weightedPull (rank := rank) d₀‖^2)*‖forcingDifference G c i hBU u v U V t‖^2+
        NormalizedDifferenceFluxOperators.curvatureConstant (rank := rank) d₀ (L := L)*curvatureEnergy G c i hBU u v U V d t := by
  filter_upwards [divergence_energy_le_ae G c i hBU u v U V d hpositiveU hpositiveV hr hχ hsχ hχU hχbound hL hdχ s hχS] with t ht
  have hQ := (pow_le_pow_left₀ (norm_nonneg _) (norm_normalizedForcing_le G c i hBU u v U V d t) 2).trans_eq (mul_pow _ _ _)
  exact ht.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hQ (by norm_num)) _).trans_eq (by ring))

end
end YangMillsUniqueness.Geometry.GeometricNormalizedDifferenceFlux
