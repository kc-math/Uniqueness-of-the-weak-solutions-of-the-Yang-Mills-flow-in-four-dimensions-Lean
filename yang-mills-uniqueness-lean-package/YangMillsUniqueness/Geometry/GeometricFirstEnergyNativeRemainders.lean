import YangMillsUniqueness.Geometry.GeometricFiniteHodgeEnergy
import YangMillsUniqueness.Analysis.ConstructedCurvatureNativeRepresentatives
import YangMillsUniqueness.Analysis.LpZeroExtensionLinear

/-! The first four literal first-energy remainders are controlled by
the SAME full native curvature difference and constructed L1 weights.
The transformed forcing-square weight is retained separately. -/
namespace YangMillsUniqueness.Geometry.GeometricFirstEnergyNativeRemainders
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞)≤4) := ⟨by norm_num⟩
private theorem component_difference {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]
    (L : Fin 4×Fin 4→H→L[ℝ] K) (C : Fin 4×Fin 4→E→L[ℝ] H) (F₁ F₂ : E) :
    (∑ α,L α (C α F₁))-(∑ α,L α (C α F₂))=(∑ α,(L α).comp (C α)) (F₁-F₂) := by
  simp only [sum_apply,ContinuousLinearMap.comp_apply,map_sub]

section NativeComponents
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
private theorem native_components_eq {t : ℝ} (ht : t∈Ioc 0 T) :
    ConstructedCompactCurvatureHodge.values O t=fun j k=>
      CurvatureScalarTestForms.tensorCoefficient b r j k (ConstructedCurvatureTestTimePrimitive.curvature O t) := by
  funext j k
  exact ConstructedCurvatureNativeRepresentatives.value_eq_component O ht j k
end NativeComponents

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
local notation "μ" => domainMeasure (ball b r)
local notation "e" => ConstructedCommonHodgeWindow.inner U V d (1/64 : ℝ)
local notation "w" => NormalizedChartTransitionWindow.window e
local notation "d₁" => GeometricPhysicalHodgeCutoffData.datum G c i hBU u v U V d
local notation "Fδ" => ConstructedGeneratorDifferenceFields.curvatureDifference U V
local notation "aδ" => ConstructedGeneratorDifferenceFields.connectionDifference U V

def nativeEnergy (t : ℝ) : ℝ := ‖Fδ t‖^2

def connectionConstant : ℝ := (2*CoulombBallSobolev.criticalConstant)^2

def valueOperator (j k : Fin 4) : Lp (TensorFiber rank) 2 μ→L[ℝ]
    Lp (MatrixFiber rank) 2 (w).sourceMeasure :=
  ∑ α : Fin 4×Fin 4,
    (SmoothChartTwoFormH1.component w (NormalizedChartTransitionWindow.window_smooth e)
      (NormalizedChartTransitionWindow.window_image e) 2 (by norm_num) j k α.1 α.2).comp
        (CurvatureScalarTestForms.tensorCoefficient b r α.1 α.2)

def valueConstant : ℝ := ∑ α : Fin 4×Fin 4,‖valueOperator G c i hBU u v U V d α.1 α.2‖^2

def connectionOperator : Lp (CoefficientFiber rank) 4 μ→L[ℝ]
    Lp (CoefficientFiber rank) 4 (volume : Measure Domain) :=
  (LpZeroExtensionLinear.map volume (w).U (w).open_patch.measurableSet 4).comp
    (NonlinearChartDifferential.pullL (w).toWindow
      (ConstructedGaugeChart.image_measure_le (w).toWindow (NormalizedChartTransitionWindow.window_image e))
      4 (by norm_num))

theorem value_difference_eq {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    ConstructedNormalizedCurvatureFlux.curvature U e t j k-
      ConstructedNormalizedCurvatureFlux.curvature V e t j k=
        valueOperator G c i hBU u v U V d j k (Fδ t) := by
  change SmoothChartTwoFormH1.values w (NormalizedChartTransitionWindow.window_smooth e)
      (NormalizedChartTransitionWindow.window_image e) 2 (by norm_num) (ConstructedCompactCurvatureHodge.values U t) j k-
    SmoothChartTwoFormH1.values w (NormalizedChartTransitionWindow.window_smooth e)
      (NormalizedChartTransitionWindow.window_image e) 2 (by norm_num) (ConstructedCompactCurvatureHodge.values V t) j k=_
  rw [native_components_eq U ht,native_components_eq V ht]
  exact component_difference
    (fun α=>SmoothChartTwoFormH1.component w (NormalizedChartTransitionWindow.window_smooth e)
      (NormalizedChartTransitionWindow.window_image e) 2 (by norm_num) j k α.1 α.2)
    (fun α=>CurvatureScalarTestForms.tensorCoefficient b r α.1 α.2) _ _

theorem value_energy_le {t : ℝ} (ht : t∈Ioc 0 T) :
    GeometricLocalizedRelativeHodge.valueEnergy G c i hBU u v U V d t≤
      valueConstant G c i hBU u v U V d*nativeEnergy G c i hBU u v U V t := by
  rw [←GeometricPhysicalLocalizedHodge.valueEnergy_eq G c i hBU u v U V d]
  change (∑ j : Fin 4,∑ k : Fin 4,‖_‖^2)≤_
  simp_rw [value_difference_eq G c i hBU u v U V d ht]
  have h (α : Fin 4×Fin 4) := pow_le_pow_left₀ (norm_nonneg _)
    ((valueOperator G c i hBU u v U V d α.1 α.2).le_opNorm (Fδ t)) 2
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun α _=>h α)
  simpa only [valueConstant,nativeEnergy,Fintype.sum_prod_type,mul_pow,←Finset.sum_mul] using hs

theorem normalized_connection_eq (t : ℝ) :
    GeometricLocalizedRelativeHodge.connectionDifference G c i hBU u v U V d t=
      connectionOperator G c i hBU u v U V d (aδ t) := by
  change connectionOperator G c i hBU u v U V d
      (U.node (projIcc 0 T hT.le t)).connection.four-
    connectionOperator G c i hBU u v U V d
      (V.node (projIcc 0 T hT.le t)).connection.four=_
  rw [←map_sub]
  rfl

theorem connection_sq_le (hr : 0<r) (t : ℝ) :
    ‖aδ t‖^2≤connectionConstant*nativeEnergy G c i hBU u v U V t := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (ConstructedGeneratorDifferenceEstimate.connection_difference_bound U V hr
      (UniformSmoothCoulombBall.absorption rank) t) 2
  simpa only [connectionConstant,nativeEnergy,mul_pow,mul_assoc] using h

theorem normalized_connection_sq_le (hr : 0<r) (t : ℝ) :
    ‖GeometricLocalizedRelativeHodge.connectionDifference G c i hBU u v U V d t‖^2≤
      ‖connectionOperator G c i hBU u v U V d‖^2*connectionConstant*
        nativeEnergy G c i hBU u v U V t := by
  rw [normalized_connection_eq G c i hBU u v U V d]
  have ho := pow_le_pow_left₀ (norm_nonneg _)
    ((connectionOperator G c i hBU u v U V d).le_opNorm (aδ t)) 2
  rw [mul_pow] at ho
  exact ho.trans ((mul_le_mul_of_nonneg_left (connection_sq_le G c i hBU u v U V hr t)
    (sq_nonneg _)).trans_eq (mul_assoc _ _ _).symm)

variable (hpV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
      (GeometricPhysicalBallPath.connectionPath G c i hBU v t)) (hr : 0<r)
local notation "CV" => GeometricPhysicalLocalizedHodge.curvatureConstant G c i hBU u v U V d
local notation "CB" => GeometricPhysicalLocalizedHodge.connectionConstant G c i hBU u v U V d
local notation "Kψ" => GeometricLocalizedRelativeHodge.secondCriticalEnergy G c i hBU u v U V d hpV hr
local notation "Kη" => GeometricMetricGeneratorEstimate.coefficient G c i hBU u v U V d₁ hpV hr
local notation "εh" => GeometricHodgeEnergyAbsorption.epsilonH G c i hBU u v U V d
local notation "Cj" => GeometricMetricConnectionRemainder.constant G c i hBU
local notation "Cc" => GeometricMetricCutoffRemainder.constant G c i hBU u v U V d₁
local notation "Ce" => GeometricMetricSecondForcingEstimate.constant G c i hBU u v U V d₁
local notation "fV" => ConstructedTemporalEvolutionFields.forcing V

def hodgeWeight (t : ℝ) : ℝ := CV*valueConstant G c i hBU u v U V d+
  CB*‖connectionOperator G c i hBU u v U V d‖^2*connectionConstant*Kψ t

theorem hodgeWeight_nonneg (t : ℝ) : 0≤hodgeWeight G c i hBU u v U V d hpV hr t := by
  have hCV := GeometricPhysicalLocalizedHodge.curvatureConstant_nonneg G c i hBU u v U V d
  have hCB := GeometricPhysicalLocalizedHodge.connectionConstant_nonneg G c i hBU u v U V d
  have hK : 0≤Kψ t := by
    change 0≤∑ j : Fin 4,∑ k : Fin 4,‖_‖^2
    exact Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  unfold hodgeWeight valueConstant connectionConstant
  positivity

theorem hodgeWeight_integrable : IntegrableOn
    (hodgeWeight G c i hBU u v U V d hpV hr) (Icc 0 T) volume :=
  (integrableOn_const (measure_Icc_lt_top.ne)).add
    ((GeometricLocalizedHodgeTime.secondCriticalEnergy_integrable G c i hBU u v U V d hpV hr).const_mul _)

theorem hodge_remainder_le {t : ℝ} (ht : t∈Ioc 0 T) :
    GeometricPhysicalLocalizedHodge.remainder G c i hBU u v U V d hpV hr t≤
      hodgeWeight G c i hBU u v U V d hpV hr t*nativeEnergy G c i hBU u v U V t := by
  have hK : 0≤Kψ t := by
    change 0≤∑ j : Fin 4,∑ k : Fin 4,‖_‖^2
    exact Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  have hv := mul_le_mul_of_nonneg_left (value_energy_le G c i hBU u v U V d ht)
    (GeometricPhysicalLocalizedHodge.curvatureConstant_nonneg G c i hBU u v U V d)
  have hb := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (normalized_connection_sq_le G c i hBU u v U V d hr t) hK)
      (GeometricPhysicalLocalizedHodge.connectionConstant_nonneg G c i hBU u v U V d)
  exact (add_le_add hv hb).trans_eq (by
    dsimp only [GeometricPhysicalLocalizedHodge.remainder,GeometricLocalizedHodgeTime.connectionCoefficient,
      hodgeWeight]
    ring)

def connectionWeight (t : ℝ) : ℝ := connectionConstant*Kη t
def forcingWeight (t : ℝ) : ℝ := connectionConstant*‖fV t‖^2

theorem connectionWeight_integrable : IntegrableOn
    (connectionWeight G c i hBU u v U V d hpV hr) (Icc 0 T) volume :=
  (GeometricMetricGeneratorEstimate.coefficient_integrable G c i hBU u v U V d₁ hpV hr).const_mul _

theorem forcingWeight_integrable : IntegrableOn
    (forcingWeight G c i hBU v V) (Icc 0 T) volume :=
  ((Lp.memLp fV).integrable_norm_pow (by decide : 2≠0)).const_mul _

theorem connection_coefficient_le (t : ℝ) :
    GeometricMetricConnectionRemainder.connectionCoefficient G c i hBU u v U V d₁ hpV hr t≤
      connectionWeight G c i hBU u v U V d hpV hr t*nativeEnergy G c i hBU u v U V t := by
  have h := mul_le_mul_of_nonneg_right (connection_sq_le G c i hBU u v U V hr t)
    (GeometricMetricGeneratorEstimate.coefficient_nonneg G c i hBU u v U V d₁ hpV hr t)
  exact h.trans_eq (by dsimp only [GeometricMetricConnectionRemainder.connectionCoefficient,connectionWeight];ring)

include hr in
theorem forcing_coefficient_le (t : ℝ) :
    GeometricMetricSecondForcingEstimate.forcingCoefficient G c i hBU u v U V t≤
      forcingWeight G c i hBU v V t*nativeEnergy G c i hBU u v U V t := by
  have h := mul_le_mul_of_nonneg_right (connection_sq_le G c i hBU u v U V hr t) (sq_nonneg ‖fV t‖)
  exact h.trans_eq (by dsimp only [GeometricMetricSecondForcingEstimate.forcingCoefficient,forcingWeight];ring)

def firstFour (t : ℝ) : ℝ :=
  εh*GeometricPhysicalLocalizedHodge.remainder G c i hBU u v U V d hpV hr t+
    4*Cj*GeometricMetricConnectionRemainder.connectionCoefficient G c i hBU u v U V d₁ hpV hr t+
    4*Cc*nativeEnergy G c i hBU u v U V t+
    (Ce/εh)*GeometricMetricSecondForcingEstimate.forcingCoefficient G c i hBU u v U V t

def weight (t : ℝ) : ℝ :=
  εh*hodgeWeight G c i hBU u v U V d hpV hr t+
    4*Cj*connectionWeight G c i hBU u v U V d hpV hr t+
    4*Cc+(Ce/εh)*forcingWeight G c i hBU v V t

theorem weight_nonneg (t : ℝ) : 0≤weight G c i hBU u v U V d hpV hr t := by
  have hh := (GeometricHodgeEnergyAbsorption.epsilonH_pos G c i hBU u v U V d).le
  have hj := GeometricMetricConnectionRemainder.constant_nonneg G c i hBU
  have hc := GeometricMetricCutoffRemainder.constant_nonneg G c i hBU u v U V d₁
  have he := GeometricMetricSecondForcingEstimate.constant_nonneg G c i hBU u v U V d₁
  have hH := hodgeWeight_nonneg G c i hBU u v U V d hpV hr t
  have hK := GeometricMetricGeneratorEstimate.coefficient_nonneg G c i hBU u v U V d₁ hpV hr t
  unfold weight connectionWeight forcingWeight connectionConstant
  positivity

theorem weight_integrable : IntegrableOn (weight G c i hBU u v U V d hpV hr) (Icc 0 T) volume :=
  ((((hodgeWeight_integrable G c i hBU u v U V d hpV hr).const_mul εh).add
      ((connectionWeight_integrable G c i hBU u v U V d hpV hr).const_mul (4*Cj))).add
        (integrableOn_const (measure_Icc_lt_top.ne))).add
          ((forcingWeight_integrable G c i hBU v V).const_mul (Ce/εh))

theorem nativeEnergy_continuous : Continuous (nativeEnergy G c i hBU u v U V) :=
  (GeometricCurvatureTestTimeEvolution.continuous_difference G c i hBU u v U V).norm.pow 2

theorem weighted_native_integrable : IntegrableOn
    (fun t=>weight G c i hBU u v U V d hpV hr t*nativeEnergy G c i hBU u v U V t)
    (Icc 0 T) volume :=
  (weight_integrable G c i hBU u v U V d hpV hr).mul_continuousOn
    (nativeEnergy_continuous G c i hBU u v U V).continuousOn isCompact_Icc

theorem firstFour_le {t : ℝ} (ht : t∈Ioc 0 T) :
    firstFour G c i hBU u v U V d hpV hr t≤
      weight G c i hBU u v U V d hpV hr t*nativeEnergy G c i hBU u v U V t := by
  have hh := (GeometricHodgeEnergyAbsorption.epsilonH_pos G c i hBU u v U V d).le
  have hj := mul_nonneg (by norm_num : (0 : ℝ)≤4) (GeometricMetricConnectionRemainder.constant_nonneg G c i hBU)
  have he := div_nonneg (GeometricMetricSecondForcingEstimate.constant_nonneg G c i hBU u v U V d₁) hh
  have hH := mul_le_mul_of_nonneg_left (hodge_remainder_le G c i hBU u v U V d hpV hr ht) hh
  have hJ := mul_le_mul_of_nonneg_left (connection_coefficient_le G c i hBU u v U V d hpV hr t) hj
  have hE := mul_le_mul_of_nonneg_left (forcing_coefficient_le G c i hBU u v U V hr t) he
  exact (add_le_add (add_le_add (add_le_add hH hJ) (le_refl (4*Cc*nativeEnergy G c i hBU u v U V t))) hE).trans_eq (by
    dsimp only [firstFour,weight]
    ring)

theorem firstFour_integrable : IntegrableOn (firstFour G c i hBU u v U V d hpV hr) (Icc 0 T) volume :=
  ((((GeometricPhysicalLocalizedHodge.remainder_integrable G c i hBU u v U V d hpV hr).const_mul εh).add
      ((GeometricMetricConnectionRemainder.connectionCoefficient_integrable G c i hBU u v U V d₁ hpV hr).const_mul (4*Cj))).add
        (((nativeEnergy_continuous G c i hBU u v U V).integrableOn_Icc).const_mul (4*Cc))).add
          ((GeometricMetricSecondForcingEstimate.forcingCoefficient_integrable G c i hBU u v U V).const_mul (Ce/εh))

theorem firstFour_prefix_le {t : ℝ} (ht : t∈Icc 0 T) :
    (∫ s in Icc 0 t,firstFour G c i hBU u v U V d hpV hr s)≤
      ∫ s in Icc 0 t,weight G c i hBU u v U V d hpV hr s*nativeEnergy G c i hBU u v U V s := by
  have hs : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc_right ht.2
  have ha : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),s∈Ioc (0 : ℝ) T := by
    rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  exact integral_mono_ae ((firstFour_integrable G c i hBU u v U V d hpV hr).mono_set hs)
    ((weighted_native_integrable G c i hBU u v U V d hpV hr).mono_set hs)
    ((ae_restrict_of_ae_restrict_of_subset hs ha).mono
      (fun _ hx=>firstFour_le G c i hBU u v U V d hpV hr hx))

theorem firstFour_prefix_eq {t : ℝ} (ht : t∈Icc 0 T) :
    (∫ s in Icc 0 t,firstFour G c i hBU u v U V d hpV hr s)=
      εh*(∫ s in Icc 0 t,GeometricPhysicalLocalizedHodge.remainder G c i hBU u v U V d hpV hr s)+
        4*Cj*(∫ s in Icc 0 t,GeometricMetricConnectionRemainder.connectionCoefficient G c i hBU u v U V d₁ hpV hr s)+
        4*Cc*(∫ s in Icc 0 t,nativeEnergy G c i hBU u v U V s)+
        (Ce/εh)*(∫ s in Icc 0 t,GeometricMetricSecondForcingEstimate.forcingCoefficient G c i hBU u v U V s) := by
  have hs : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc_right ht.2
  have hH := ((GeometricPhysicalLocalizedHodge.remainder_integrable G c i hBU u v U V d hpV hr).mono_set hs).const_mul εh
  have hJ := ((GeometricMetricConnectionRemainder.connectionCoefficient_integrable G c i hBU u v U V d₁ hpV hr).mono_set hs).const_mul (4*Cj)
  have hN : IntegrableOn (fun s=>4*Cc*nativeEnergy G c i hBU u v U V s) (Icc 0 t) volume :=
    ((nativeEnergy_continuous G c i hBU u v U V).integrableOn_Icc).const_mul (4*Cc)
  have hE := ((GeometricMetricSecondForcingEstimate.forcingCoefficient_integrable G c i hBU u v U V).mono_set hs).const_mul (Ce/εh)
  change (∫ s in Icc 0 t,
    εh*GeometricPhysicalLocalizedHodge.remainder G c i hBU u v U V d hpV hr s+
      4*Cj*GeometricMetricConnectionRemainder.connectionCoefficient G c i hBU u v U V d₁ hpV hr s+
      4*Cc*nativeEnergy G c i hBU u v U V s+
      (Ce/εh)*GeometricMetricSecondForcingEstimate.forcingCoefficient G c i hBU u v U V s)=_
  have hAdd₃ := integral_add ((hH.add hJ).add hN) hE
  have hAdd₂ := integral_add (hH.add hJ) hN
  have hAdd₁ := integral_add hH hJ
  simp only [Pi.add_apply] at hAdd₃ hAdd₂ hAdd₁
  rw [hAdd₃,hAdd₂,hAdd₁]
  simp only [integral_const_mul]

section PointData
variable (cap : Index G c→ℝ) {A : Type*} [Fintype A] (point : A→M)
  (data : ∀ a,GeometricFiniteTemporalCutoffCover.PointData G c u v hT cap (point a))
  (orbitU : ∀ j,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u j)
  (orbitV : ∀ j,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v j)
local notation "D" => data
local notation "hp" => GeometricFiniteHodgeEnergy.positiveRight G c u v hT cap point data orbitU orbitV

def pointWeight (a : A) : ℝ→ℝ := weight G c (D a).ball.index (D a).ball.inside u v
  (D a).pair.left (D a).pair.right (D a).datum (hp a) (D a).ball.positive

omit [Fintype A] in
theorem pointWeight_integrable (a : A) : IntegrableOn
    (pointWeight G c u v cap point data orbitU orbitV a) (Icc 0 T) volume :=
  weight_integrable G c (D a).ball.index (D a).ball.inside u v (D a).pair.left (D a).pair.right
    (D a).datum (hp a) (D a).ball.positive

omit [Fintype A] in
theorem localError_le (ε : ℝ) (a : A) {t : ℝ} (ht : t∈Icc 0 T) :
    GeometricFiniteHodgeEnergy.localError G c u v hT cap point data orbitU orbitV ε a t≤
      (∫ s in Icc 0 t,pointWeight G c u v cap point data orbitU orbitV a s*
        ‖ConstructedGeneratorDifferenceFields.curvatureDifference (D a).pair.left (D a).pair.right s‖^2)+
      (GeometricMetricGeneratorEstimate.comparisonConstant G c (D a).ball.index (D a).ball.inside
        u v (D a).pair.left (D a).pair.right (GeometricFiniteHodgeEnergy.physicalDatum G c u v hT cap point data a)/
          GeometricFiniteHodgeEnergy.leadingParameter G c ε)*
        (∫ s in Icc 0 t,GeometricMetricGeneratorEstimate.coefficient G c (D a).ball.index (D a).ball.inside
          u v (D a).pair.left (D a).pair.right (GeometricFiniteHodgeEnergy.physicalDatum G c u v hT cap point data a)
          (hp a) (D a).ball.positive s*GeometricFiniteHodgeEnergy.localEnergy G c u v hT cap point data a s) := by
  have h := firstFour_prefix_le G c (D a).ball.index (D a).ball.inside u v (D a).pair.left (D a).pair.right
    (D a).datum (hp a) (D a).ball.positive ht
  rw [firstFour_prefix_eq G c (D a).ball.index (D a).ball.inside u v (D a).pair.left (D a).pair.right
    (D a).datum (hp a) (D a).ball.positive ht] at h
  exact add_le_add_left h _

end PointData
end
end YangMillsUniqueness.Geometry.GeometricFirstEnergyNativeRemainders
