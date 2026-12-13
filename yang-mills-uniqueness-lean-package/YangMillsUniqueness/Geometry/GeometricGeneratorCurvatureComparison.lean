import YangMillsUniqueness.Geometry.GeometricTemporalForcingComparison
import YangMillsUniqueness.Geometry.GeometricGeneratorDifferenceEstimate
import YangMillsUniqueness.Analysis.QuadraticAbsorption

/-! The SAME geometric generator comparison is bounded by actual
relative covariant curvature derivatives and the original-ball native
curvature difference. Differentiated metric and [b,F2] terms enter a
constructed measurable coefficient. No time integrability of that
coefficient or global cover transfer is assumed or asserted. -/
namespace YangMillsUniqueness.Geometry.GeometricGeneratorCurvatureComparison
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open MetricCurvatureFluxCoefficients
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem finite_square_bound {J : Type*} [Fintype J]
    (x a b R : J → ℝ) (f D : ℝ)
    (hx : ∀ j,0≤x j) (ha : ∀ j,0≤a j) (hb : ∀ j,0≤b j)
    (hR : ∀ j,0≤R j) (hf : 0≤f)
    (hle : ∀ j,x j≤a j*f+b j*R j) (hRD : ∀ j,(R j)^2≤D) :
    (∑ j,x j)^2≤(2*(Fintype.card J : ℝ))*((∑ j,(a j)^2)*f^2+(∑ j,(b j)^2)*D) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : J => (1 : ℝ)) x
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hcs
  have hterm (j : J) : (x j)^2≤2*(a j)^2*f^2+2*(b j)^2*D := by
    have hs := QuadraticAbsorption.square_sum (hx j) (mul_nonneg (ha j) hf)
      (mul_nonneg (hb j) (hR j)) (hle j)
    have hm := mul_le_mul_of_nonneg_left (hRD j) (mul_nonneg (by norm_num : (0 : ℝ)≤2) (sq_nonneg (b j)))
    nlinarith only [hs,hm]
  have hs : (∑ j,(x j)^2)≤2*((∑ j,(a j)^2)*f^2+(∑ j,(b j)^2)*D) := by
    calc
      _ ≤ ∑ j,(2*(a j)^2*f^2+2*(b j)^2*D) := Finset.sum_le_sum (fun j _ => hterm j)
      _ = _ := by
        simp_rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum]
        ring
  have hm := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (Fintype.card J) : (0 : ℝ)≤_)
  exact hcs.trans (hm.trans_eq (by ring))

abbrev Pair := Fin 4×Fin 4
abbrev TermIndex := Fin 4×(Fin 4×Pair)

def projectionNorm (rank : ℕ) (b : Domain) (r : ℝ) (z : Pair) : ℝ :=
  ‖CurvatureScalarTestForms.tensorCoefficient (rank := rank) b r z.1 z.2‖

theorem projectionNorm_nonneg (rank : ℕ) (b : Domain) (r : ℝ) (z : Pair) :
    0≤projectionNorm rank b r z := norm_nonneg _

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
  (hU : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU v t)) (hr : 0<r)

local notation "s" => GeometricBallSmoothEquation.patch G c i hBU
local notation "ν" => volume.restrict (Ioo (0 : ℝ) T)
local notation "Fδ" => GeometricCurvatureTestTimeEvolution.difference G c i hBU u v U V

def metricCoefficient (α : TermIndex) : ℝ :=
  bound (V := MatrixFiber rank) s α.2.2.1 α.2.2.2 α.2.1 α.1

def derivativeCoefficient (α : TermIndex) : ℝ :=
  derivativeBound (V := MatrixFiber rank) s α.2.2.1 α.2.2.2 α.2.1 α.1 α.2.1

def coercivity : ℝ := (s).densityLower/(s).traceBound

def gradientConstant : ℝ := (2*(Fintype.card TermIndex : ℝ))*(∑ α : TermIndex,(metricCoefficient G c i hBU α)^2)/(coercivity G c i hBU)^2

def linearCoefficient (t : ℝ) (α : TermIndex) : ℝ :=
  derivativeCoefficient G c i hBU α*projectionNorm rank b r α.2.2+
    4*CoulombBallSobolev.criticalConstant*metricCoefficient G c i hBU α*
      ‖ConstructedCurvatureGradientFields.critical V hV hr α.2.2.1 α.2.2.2 t‖

def curvatureCoefficient (t : ℝ) : ℝ :=
  (2*(Fintype.card TermIndex : ℝ))*(∑ α : TermIndex,(linearCoefficient G c i hBU v V hV hr t α)^2)/(coercivity G c i hBU)^2

def relativeEnergy (t : ℝ) : ℝ := ∑ z : Pair,
  ‖ConstructedCovariantCurvatureDifference.relative U V hU hV hr z.1 z.2 t‖^2

def nativeCurvatureEnergy (t : ℝ) : ℝ := ‖Fδ t‖^2

def generatorConstant : ℝ := 8*gradientConstant G c i hBU

def generatorCoefficient (t : ℝ) : ℝ :=
  8*curvatureCoefficient G c i hBU v V hV hr t+GeometricGeneratorDifferenceEstimate.weight G c i hBU v V t

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem metricCoefficient_nonneg (α : TermIndex) : 0≤metricCoefficient G c i hBU α :=
  bound_nonneg s _ _ _ _

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem derivativeCoefficient_nonneg (α : TermIndex) : 0≤derivativeCoefficient G c i hBU α :=
  derivativeBound_nonneg s _ _ _ _ _

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem coercivity_pos : 0<coercivity G c i hBU :=
  div_pos (s).densityLower_pos (s).traceBound_pos

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem gradientConstant_nonneg : 0≤gradientConstant G c i hBU := by
  unfold gradientConstant
  positivity

theorem curvatureCoefficient_nonneg (t : ℝ) : 0≤curvatureCoefficient G c i hBU v V hV hr t := by
  unfold curvatureCoefficient
  positivity

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem generatorConstant_nonneg : 0≤generatorConstant G c i hBU :=
  mul_nonneg (by norm_num) (gradientConstant_nonneg G c i hBU)

theorem generatorCoefficient_nonneg (t : ℝ) : 0≤generatorCoefficient G c i hBU v V hV hr t :=
  add_nonneg (mul_nonneg (by norm_num) (curvatureCoefficient_nonneg G c i hBU v V hV hr t))
    (GeometricGeneratorDifferenceEstimate.weight_nonneg G c i hBU v V t)

theorem relativeEnergy_nonneg (t : ℝ) : 0≤relativeEnergy G c i hBU u v U V hU hV hr t :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem value_eq_projection {t : ℝ} (ht : t∈Ioc 0 T) (z : Pair) :
    ConstructedCovariantCurvatureDifference.value U V z.1 z.2 t=
      CurvatureScalarTestForms.tensorCoefficient b r z.1 z.2 (Fδ t) := by
  rw [ConstructedCovariantCurvatureDifference.value,
    ConstructedCurvatureGradientFields.value_at U ht,ConstructedCurvatureGradientFields.value_at V ht]
  exact (map_sub (CurvatureScalarTestForms.tensorCoefficient b r z.1 z.2)
    (U.node (projIcc 0 T hT.le t)).connection.curvature
    (V.node (projIcc 0 T hT.le t)).connection.curvature).symm

theorem value_norm_le {t : ℝ} (ht : t∈Ioc 0 T) (z : Pair) :
    ‖ConstructedCovariantCurvatureDifference.value U V z.1 z.2 t‖≤
      projectionNorm rank b r z*‖Fδ t‖ := by
  rw [value_eq_projection G c i hBU u v U V ht z]
  exact (CurvatureScalarTestForms.tensorCoefficient b r z.1 z.2).le_opNorm _

private theorem entry_le_sum (x : Pair → ℝ) (hx : ∀ z,0≤x z) (z : Pair) : x z≤∑ a,x a :=
  Finset.single_le_sum (fun a _ => hx a) (Finset.mem_univ z)

theorem comparisonTerm_le {t : ℝ} (ht : t∈Ioc 0 T) (α : TermIndex) :
    (derivativeCoefficient G c i hBU α*‖ConstructedCovariantCurvatureDifference.value U V α.2.2.1 α.2.2.2 t‖+
      metricCoefficient G c i hBU α*(
        ‖ConstructedCovariantCurvatureDifference.relative U V hU hV hr α.2.2.1 α.2.2.2 t‖+
        2*‖ConstructedGeneratorDifferenceFields.connectionDifference U V t‖*
          ‖ConstructedCurvatureGradientFields.critical V hV hr α.2.2.1 α.2.2.2 t‖))≤
      linearCoefficient G c i hBU v V hV hr t α*‖Fδ t‖+
        metricCoefficient G c i hBU α*‖ConstructedCovariantCurvatureDifference.relative U V hU hV hr α.2.2.1 α.2.2.2 t‖ := by
  have hv := mul_le_mul_of_nonneg_left (value_norm_le G c i hBU u v U V ht α.2.2)
    (derivativeCoefficient_nonneg G c i hBU α)
  have hb := ConstructedGeneratorDifferenceEstimate.connection_difference_bound U V hr
    (UniformSmoothCoulombBall.absorption rank) t
  change ‖ConstructedGeneratorDifferenceFields.connectionDifference U V t‖≤
    2*CoulombBallSobolev.criticalConstant*‖Fδ t‖ at hb
  have hm := mul_le_mul_of_nonneg_right hb
    (mul_nonneg (by norm_num : (0 : ℝ)≤2)
      (norm_nonneg (ConstructedCurvatureGradientFields.critical V hV hr α.2.2.1 α.2.2.2 t)))
  have hmb := mul_le_mul_of_nonneg_left hm (metricCoefficient_nonneg G c i hBU α)
  dsimp only [linearCoefficient]
  nlinarith only [hv,hmb]

theorem comparisonBound_sq_le {t : ℝ} (ht : t∈Ioc 0 T) :
    (GeometricTemporalForcingComparison.comparisonBound G c i hBU u v U V hU hV hr t)^2≤
      (2*(Fintype.card TermIndex : ℝ))*
        ((∑ α : TermIndex,(linearCoefficient G c i hBU v V hV hr t α)^2)*nativeCurvatureEnergy G c i hBU u v U V t+
          (∑ α : TermIndex,(metricCoefficient G c i hBU α)^2)*relativeEnergy G c i hBU u v U V hU hV hr t) := by
  let X : TermIndex → ℝ := fun α =>
    derivativeCoefficient G c i hBU α*‖ConstructedCovariantCurvatureDifference.value U V α.2.2.1 α.2.2.2 t‖+
      metricCoefficient G c i hBU α*(
        ‖ConstructedCovariantCurvatureDifference.relative U V hU hV hr α.2.2.1 α.2.2.2 t‖+
        2*‖ConstructedGeneratorDifferenceFields.connectionDifference U V t‖*
          ‖ConstructedCurvatureGradientFields.critical V hV hr α.2.2.1 α.2.2.2 t‖)
  have he := finite_square_bound X (linearCoefficient G c i hBU v V hV hr t)
    (metricCoefficient G c i hBU)
    (fun α => ‖ConstructedCovariantCurvatureDifference.relative U V hU hV hr α.2.2.1 α.2.2.2 t‖)
    ‖Fδ t‖ (relativeEnergy G c i hBU u v U V hU hV hr t)
    (by
      intro α
      simp only [X]
      exact add_nonneg
        (mul_nonneg (derivativeCoefficient_nonneg G c i hBU α) (norm_nonneg _))
        (mul_nonneg (metricCoefficient_nonneg G c i hBU α) (by positivity)))
    (by
      intro α
      simp only [linearCoefficient]
      exact add_nonneg
        (mul_nonneg (derivativeCoefficient_nonneg G c i hBU α) (projectionNorm_nonneg rank b r α.2.2))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) CoulombBallSobolev.criticalConstant_nonneg)
          (metricCoefficient_nonneg G c i hBU α)) (norm_nonneg _)))
    (metricCoefficient_nonneg G c i hBU) (fun _ => norm_nonneg _) (norm_nonneg _)
    (comparisonTerm_le G c i hBU u v U V hU hV hr ht)
    (fun α => entry_le_sum (fun z : Pair => ‖ConstructedCovariantCurvatureDifference.relative U V hU hV hr z.1 z.2 t‖^2)
      (fun _ => sq_nonneg _) α.2.2)
  have hX : (∑ α : TermIndex,X α)=GeometricTemporalForcingComparison.comparisonBound G c i hBU u v U V hU hV hr t := by
    simp only [TermIndex,X,Fintype.sum_prod_type,GeometricTemporalForcingComparison.comparisonBound,
      derivativeCoefficient,metricCoefficient]
  rwa [hX] at he

theorem forcing_energy_le_ae : ∀ᵐ t ∂ν,
    ‖GeometricGeneratorDifferenceEstimate.forcingDifference G c i hBU u v U V t‖^2≤
      gradientConstant G c i hBU*relativeEnergy G c i hBU u v U V hU hV hr t+
        curvatureCoefficient G c i hBU v V hV hr t*nativeCurvatureEnergy G c i hBU u v U V t := by
  filter_upwards [GeometricTemporalForcingComparison.ae_forcing_difference_le G c i hBU u v U V hU hV hr,
    ae_restrict_mem measurableSet_Ioo] with t hf ht
  have hs := pow_le_pow_left₀ (norm_nonneg _) hf 2
  rw [div_pow] at hs
  have hc := div_le_div_of_nonneg_right
    (comparisonBound_sq_le G c i hBU u v U V hU hV hr ⟨ht.1,ht.2.le⟩) (sq_nonneg (coercivity G c i hBU))
  change ‖GeometricGeneratorDifferenceEstimate.forcingDifference G c i hBU u v U V t‖^2≤
    (GeometricTemporalForcingComparison.comparisonBound G c i hBU u v U V hU hV hr t)^2/(coercivity G c i hBU)^2 at hs
  exact (hs.trans hc).trans_eq (by dsimp only [gradientConstant,curvatureCoefficient];ring)

theorem generator_energy_le_ae : ∀ᵐ t ∂ν,
    GeometricGeneratorDifferenceEstimate.energy G c i hBU u v U V t≤
      generatorConstant G c i hBU*relativeEnergy G c i hBU u v U V hU hV hr t+
        generatorCoefficient G c i hBU v V hV hr t*nativeCurvatureEnergy G c i hBU u v U V t := by
  have he := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
    (GeometricGeneratorDifferenceEstimate.ae_energy_bound G c i hBU u v U V hr)
  filter_upwards [he,forcing_energy_le_ae G c i hBU u v U V hU hV hr] with t he hf
  dsimp only [generatorConstant,generatorCoefficient,nativeCurvatureEnergy] at hf ⊢
  have hm := mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ)≤8)
  nlinarith only [he,hm]


theorem generator_gradient_energy_le_ae : ∀ᵐ t ∂ν,
    ‖ConstructedGeneratorDifferenceFields.gradient U V t‖^2≤
      generatorConstant G c i hBU*relativeEnergy G c i hBU u v U V hU hV hr t+
        generatorCoefficient G c i hBU v V hV hr t*nativeCurvatureEnergy G c i hBU u v U V t := by
  filter_upwards [generator_energy_le_ae G c i hBU u v U V hU hV hr] with t ht
  have hp : ‖ConstructedGeneratorDifferenceFields.gradient U V t‖^2≤
      GeometricGeneratorDifferenceEstimate.energy G c i hBU u v U V t := by
    change ‖U.temporal.spatial t-V.temporal.spatial t‖^2≤
      ‖U.temporal.velocity t-V.temporal.velocity t‖^2+‖U.temporal.spatial t-V.temporal.spatial t‖^2
    linarith [sq_nonneg ‖U.temporal.velocity t-V.temporal.velocity t‖]
  exact hp.trans ht

theorem relativeEnergy_stronglyMeasurable :
    StronglyMeasurable (relativeEnergy G c i hBU u v U V hU hV hr) :=
  Finset.stronglyMeasurable_fun_sum Finset.univ (fun (z : Pair) _ =>
    (ConstructedCovariantCurvatureDifference.relative_stronglyMeasurable U V hU hV hr z.1 z.2).norm.pow 2)

theorem linearCoefficient_stronglyMeasurable (α : TermIndex) :
    StronglyMeasurable (fun t => linearCoefficient G c i hBU v V hV hr t α) := by
  dsimp only [linearCoefficient]
  exact stronglyMeasurable_const.add (stronglyMeasurable_const.mul
    (ConstructedCurvatureGradientFields.critical_stronglyMeasurable V hV hr α.2.2.1 α.2.2.2).norm)

theorem curvatureCoefficient_stronglyMeasurable :
    StronglyMeasurable (curvatureCoefficient G c i hBU v V hV hr) := by
  have hs : StronglyMeasurable (fun t => ∑ α : TermIndex,(linearCoefficient G c i hBU v V hV hr t α)^2) :=
    Finset.stronglyMeasurable_fun_sum Finset.univ (fun (α : TermIndex) _ =>
      (linearCoefficient_stronglyMeasurable G c i hBU v V hV hr α).pow 2)
  change StronglyMeasurable (fun t => (2*(Fintype.card TermIndex : ℝ))*
    (∑ α : TermIndex,(linearCoefficient G c i hBU v V hV hr t α)^2)/(coercivity G c i hBU)^2)
  simp only [div_eq_mul_inv]
  exact (stronglyMeasurable_const.mul hs).mul stronglyMeasurable_const

theorem generatorCoefficient_stronglyMeasurable :
    StronglyMeasurable (generatorCoefficient G c i hBU v V hV hr) := by
  change StronglyMeasurable (fun t => 8*curvatureCoefficient G c i hBU v V hV hr t+
    128*CoulombBallSobolev.criticalConstant^2*‖V.temporal.critical t‖^2)
  exact (stronglyMeasurable_const.mul (curvatureCoefficient_stronglyMeasurable G c i hBU v V hV hr)).add
    (stronglyMeasurable_const.mul ((Lp.stronglyMeasurable V.temporal.critical).norm.pow 2))

theorem nativeCurvatureEnergy_nonneg (t : ℝ) : 0≤nativeCurvatureEnergy G c i hBU u v U V t := sq_nonneg _

theorem nativeCurvatureEnergy_continuous : Continuous (nativeCurvatureEnergy G c i hBU u v U V) :=
  (GeometricCurvatureTestTimeEvolution.continuous_difference G c i hBU u v U V).norm.pow 2


theorem generator_energy_le_ae_closed : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    GeometricGeneratorDifferenceEstimate.energy G c i hBU u v U V t≤
      generatorConstant G c i hBU*relativeEnergy G c i hBU u v U V hU hV hr t+
        generatorCoefficient G c i hBU v V hV hr t*nativeCurvatureEnergy G c i hBU u v U V t := by
  have he := generator_energy_le_ae G c i hBU u v U V hU hV hr
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at he

theorem generator_gradient_energy_le_ae_closed : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    ‖ConstructedGeneratorDifferenceFields.gradient U V t‖^2≤
      generatorConstant G c i hBU*relativeEnergy G c i hBU u v U V hU hV hr t+
        generatorCoefficient G c i hBU v V hV hr t*nativeCurvatureEnergy G c i hBU u v U V t := by
  have he := generator_gradient_energy_le_ae G c i hBU u v U V hU hV hr
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at he

end
end YangMillsUniqueness.Geometry.GeometricGeneratorCurvatureComparison
