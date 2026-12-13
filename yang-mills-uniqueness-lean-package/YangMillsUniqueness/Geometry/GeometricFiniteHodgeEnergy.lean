import YangMillsUniqueness.Geometry.GeometricFiniteTemporalCutoffCover
import YangMillsUniqueness.Geometry.GeometricHodgeEnergyAbsorption
import YangMillsUniqueness.Geometry.GeometricGeneratorCurvatureComparison
import YangMillsUniqueness.Geometry.GeometricArbitraryBallCurvatureEnergy

/-! Actual finite cutoff energies and the first Hodge absorption. The
generator Young parameter is normalized using only the fixed canonical
parents, before adaptive balls, cutoffs, outputs or their cardinality.
Every larger-region error remains explicit. -/
namespace YangMillsUniqueness.Geometry.GeometricFiniteHodgeEnergy
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞)≤4) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
local notation "parents" => Index G c
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)

def parentGeneratorConstant (i : parents) : ℝ :=
  8*((2*(Fintype.card GeometricGeneratorCurvatureComparison.TermIndex : ℝ))*
    (∑ α : GeometricGeneratorCurvatureComparison.TermIndex,
      (MetricCurvatureFluxCoefficients.bound (V := MatrixFiber rank) (patches i)
        α.2.2.1 α.2.2.2 α.2.1 α.1)^2)/
    ((patches i).densityLower/(patches i).traceBound)^2)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem parentGeneratorConstant_nonneg (i : parents) : 0≤parentGeneratorConstant G c i := by
  unfold parentGeneratorConstant
  positivity

/- Restricting the physical ball retains exactly the parent K and its
metric sup bounds; no adaptive geometry enters this leading constant. -/
omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem generatorConstant_eq_parent (i : parents) {b : Domain} {r : ℝ}
    (hBU : ball b r⊆(patches i).U) :
    GeometricGeneratorCurvatureComparison.generatorConstant G c i hBU=parentGeneratorConstant G c i := rfl

def parentGeneratorSum : ℝ := ∑ i : parents,parentGeneratorConstant G c i

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem parentGeneratorSum_nonneg : 0≤parentGeneratorSum G c :=
  Finset.sum_nonneg (fun i _ => parentGeneratorConstant_nonneg G c i)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem parentGeneratorConstant_le_sum (i : parents) :
    parentGeneratorConstant G c i≤parentGeneratorSum G c :=
  Finset.single_le_sum (fun j _ => parentGeneratorConstant_nonneg G c j) (Finset.mem_univ i)

def leadingParameter (ε : ℝ) : ℝ := ε/(parentGeneratorSum G c+1)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem leadingParameter_pos {ε : ℝ} (hε : 0<ε) : 0<leadingParameter G c ε := by
  have hC := parentGeneratorSum_nonneg G c
  unfold leadingParameter
  positivity

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem leadingParameter_mul_generator_le {ε : ℝ} (hε : 0<ε) (i : parents)
    {b : Domain} {r : ℝ} (hBU : ball b r⊆(patches i).U) :
    leadingParameter G c ε*GeometricGeneratorCurvatureComparison.generatorConstant G c i hBU≤ε := by
  rw [generatorConstant_eq_parent]
  have hp := leadingParameter_pos G c hε
  have hC := parentGeneratorSum_nonneg G c
  have he : leadingParameter G c ε*(parentGeneratorSum G c+1)=ε :=
    div_mul_cancel₀ ε (ne_of_gt (by positivity))
  have hb := mul_le_mul_of_nonneg_left (parentGeneratorConstant_le_sum G c i) hp.le
  nlinarith

variable {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (cap : Index G c → ℝ) {A : Type*} [Fintype A] (point : A → M)
  (data : ∀ a,GeometricFiniteTemporalCutoffCover.PointData G c u v hT cap (point a))
local notation "datum" => data

def physicalDatum (a : A) := GeometricPhysicalHodgeCutoffData.datum G c
  (datum a).ball.index (datum a).ball.inside u v (datum a).pair.left (datum a).pair.right (datum a).datum

def localEnergy (a : A) (t : ℝ) : ℝ := GeometricPhysicalCurvatureMetricEnergy.energy G c
  (datum a).ball.index (datum a).ball.inside u v (datum a).pair.left (datum a).pair.right
  (physicalDatum G c u v hT cap point data a) t

def localDissipation (a : A) (t : ℝ) : ℝ := GeometricPhysicalCurvatureForcingDissipation.dissipation G c
  (datum a).ball.index (datum a).ball.inside u v (datum a).pair.left (datum a).pair.right
  (physicalDatum G c u v hT cap point data a) t

def energy (t : ℝ) : ℝ := ∑ a : A,localEnergy G c u v hT cap point data a t
def dissipation (t : ℝ) : ℝ := ∑ a : A,localDissipation G c u v hT cap point data a t

omit [Fintype A] in
theorem localEnergy_nonneg (a : A) (t : ℝ) : 0≤localEnergy G c u v hT cap point data a t :=
  GeometricPhysicalCurvatureMetricEnergy.energy_nonneg G c (datum a).ball.index (datum a).ball.inside
    u v (datum a).pair.left (datum a).pair.right _ t

omit [Fintype A] in
theorem localDissipation_nonneg (a : A) (t : ℝ) : 0≤localDissipation G c u v hT cap point data a t :=
  GeometricPhysicalCurvatureForcingDissipation.dissipation_nonneg G c (datum a).ball.index (datum a).ball.inside
    u v (datum a).pair.left (datum a).pair.right _ t

theorem energy_nonneg (t : ℝ) : 0≤energy G c u v hT cap point data t :=
  Finset.sum_nonneg (fun a _ => localEnergy_nonneg G c u v hT cap point data a t)

theorem dissipation_nonneg (t : ℝ) : 0≤dissipation G c u v hT cap point data t :=
  Finset.sum_nonneg (fun a _ => localDissipation_nonneg G c u v hT cap point data a t)

theorem energy_initial : energy G c u v hT cap point data 0=0 := by
  apply Finset.sum_eq_zero
  intro a _
  exact GeometricPhysicalCurvatureMetricEnergy.energy_initial G c (datum a).ball.index (datum a).ball.inside
    u v (datum a).pair.left (datum a).pair.right _ (datum a).ball.positive

omit [Fintype A] in
theorem localDissipation_integrable (a : A) :
    IntegrableOn (localDissipation G c u v hT cap point data a) (Icc 0 T) volume :=
  GeometricPhysicalCurvatureForcingDissipation.dissipation_integrable G c (datum a).ball.index (datum a).ball.inside
    u v (datum a).pair.left (datum a).pair.right _

theorem dissipation_integrable : IntegrableOn (dissipation G c u v hT cap point data) (Icc 0 T) volume :=
  integrable_finsetSum Finset.univ (fun a _ => localDissipation_integrable G c u v hT cap point data a)

variable (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)

set_option linter.defProp false in
def positiveLeft (a : A) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G
      (chartAt Domain (CompactBundleCover.centers (datum a).ball.index) (point a))
      (GeometricPhysicalBallPath.connectionPath G c (datum a).ball.index (datum a).ball.inside u t) :=
  GeometricArbitraryBallCurvatureEnergy.positive_from_orbit G c u v orbitU orbitV false
    (datum a).ball.index (datum a).ball.inside t ht

set_option linter.defProp false in
def positiveRight (a : A) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G
      (chartAt Domain (CompactBundleCover.centers (datum a).ball.index) (point a))
      (GeometricPhysicalBallPath.connectionPath G c (datum a).ball.index (datum a).ball.inside v t) :=
  GeometricArbitraryBallCurvatureEnergy.positive_from_orbit G c u v orbitU orbitV true
    (datum a).ball.index (datum a).ball.inside t ht

def gradientEnergy (a : A) (t : ℝ) : ℝ :=
  ‖ConstructedGeneratorDifferenceFields.gradient (datum a).pair.left (datum a).pair.right t‖^2

def gradientSum (t : ℝ) : ℝ := ∑ a : A,gradientEnergy G c u v hT cap point data a t

omit [Fintype A] in
theorem gradientEnergy_integrable (a : A) :
    IntegrableOn (gradientEnergy G c u v hT cap point data a) (Icc 0 T) volume :=
  ((Lp.memLp (datum a).pair.left.temporal.spatial).sub
    (Lp.memLp (datum a).pair.right.temporal.spatial)).integrable_norm_pow (by decide : 2≠0)

/-- All five actual remainders from the SAME local first absorption.
The larger native curvature and connection errors are not replaced. -/
def localError (ε : ℝ) (a : A) (t : ℝ) : ℝ :=
  let D := datum a
  let d₁ := physicalDatum G c u v hT cap point data a
  let εh := GeometricHodgeEnergyAbsorption.epsilonH G c D.ball.index D.ball.inside u v
    D.pair.left D.pair.right D.datum
  εh*(∫ τ in Icc 0 t,GeometricPhysicalLocalizedHodge.remainder G c D.ball.index D.ball.inside u v
    D.pair.left D.pair.right D.datum (positiveRight G c u v hT cap point data orbitU orbitV a) D.ball.positive τ)+
  4*GeometricMetricConnectionRemainder.constant G c D.ball.index D.ball.inside*
    (∫ τ in Icc 0 t,GeometricMetricConnectionRemainder.connectionCoefficient G c D.ball.index D.ball.inside
      u v D.pair.left D.pair.right d₁ (positiveRight G c u v hT cap point data orbitU orbitV a) D.ball.positive τ)+
  4*GeometricMetricCutoffRemainder.constant G c D.ball.index D.ball.inside u v D.pair.left D.pair.right d₁*
    (∫ τ in Icc 0 t,‖GeometricCurvatureTestTimeEvolution.difference G c D.ball.index D.ball.inside
      u v D.pair.left D.pair.right τ‖^2)+
  (GeometricMetricSecondForcingEstimate.constant G c D.ball.index D.ball.inside u v D.pair.left D.pair.right d₁/εh)*
    (∫ τ in Icc 0 t,GeometricMetricSecondForcingEstimate.forcingCoefficient G c D.ball.index D.ball.inside
      u v D.pair.left D.pair.right τ)+
  (GeometricMetricGeneratorEstimate.comparisonConstant G c D.ball.index D.ball.inside u v D.pair.left D.pair.right d₁/
    leadingParameter G c ε)*
    (∫ τ in Icc 0 t,GeometricMetricGeneratorEstimate.coefficient G c D.ball.index D.ball.inside
      u v D.pair.left D.pair.right d₁ (positiveRight G c u v hT cap point data orbitU orbitV a) D.ball.positive τ*
        localEnergy G c u v hT cap point data a τ)

omit [Fintype A] in
theorem local_first_absorption {ε : ℝ} (hε : 0<ε) (a : A) {t : ℝ} (ht : t∈Icc 0 T) :
    localEnergy G c u v hT cap point data a t+
      (∫ τ in Icc 0 t,localDissipation G c u v hT cap point data a τ)≤
    leadingParameter G c ε*(∫ τ in Icc 0 t,gradientEnergy G c u v hT cap point data a τ)+
      localError G c u v hT cap point data orbitU orbitV ε a t := by
  have he := GeometricHodgeEnergyAbsorption.energy_le G c (datum a).ball.index (datum a).ball.inside
    u v (datum a).pair.left (datum a).pair.right (datum a).datum
    (positiveLeft G c u v hT cap point data orbitU orbitV a)
    (positiveRight G c u v hT cap point data orbitU orbitV a) (datum a).ball.positive
    (leadingParameter_pos G c hε) ht
  convert he using 1 <;> simp only [localEnergy,localDissipation,gradientEnergy,localError,physicalDatum]; ring

/-- A genuine finite first-absorption inequality on the actual outputs.
No global transfer or second generator absorption is supplied as input. -/
theorem energy_le {ε : ℝ} (hε : 0<ε) {t : ℝ} (ht : t∈Icc 0 T) :
    energy G c u v hT cap point data t+(∫ τ in Icc 0 t,dissipation G c u v hT cap point data τ)≤
      leadingParameter G c ε*(∫ τ in Icc 0 t,gradientSum G c u v hT cap point data τ)+
        ∑ a : A,localError G c u v hT cap point data orbitU orbitV ε a t := by
  have hs := Finset.sum_le_sum (fun a (_ : a∈(Finset.univ : Finset A)) =>
    local_first_absorption G c u v hT cap point data orbitU orbitV hε a ht)
  have hsub : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc_right ht.2
  have hD (a : A) : IntegrableOn (localDissipation G c u v hT cap point data a) (Icc 0 t) volume :=
    (localDissipation_integrable G c u v hT cap point data a).mono_set hsub
  have hG (a : A) : IntegrableOn (gradientEnergy G c u v hT cap point data a) (Icc 0 t) volume :=
    (gradientEnergy_integrable G c u v hT cap point data a).mono_set hsub
  simpa only [energy,dissipation,gradientSum,integral_finsetSum Finset.univ (fun a _ => hD a),
    integral_finsetSum Finset.univ (fun a _ => hG a),Finset.sum_add_distrib,←Finset.mul_sum] using hs

omit [Fintype A] in
theorem localEnergy_continuous (a : A) : Continuous (localEnergy G c u v hT cap point data a) := by
  let D := datum a
  let d₁ := physicalDatum G c u v hT cap point data a
  let χ := GeometricCommonPhysicalCurvatureCutoff.cutoff G c D.ball.index D.ball.inside u v D.pair.left D.pair.right d₁
  have hn : Continuous (GeometricPhysicalCurvatureMetricEnergy.native G c D.ball.index D.ball.inside
      u v D.pair.left D.pair.right d₁) :=
    (SmoothBallMultiplier.multiply (V := TensorFiber rank) _ _ χ χ.continuous).continuous.comp
      (GeometricCurvatureTestTimeEvolution.continuous_difference G c D.ball.index D.ball.inside u v D.pair.left D.pair.right)
  exact continuous_const.mul (hn.inner
    ((MetricPatchWeakPairing.twoOperator (V := MatrixFiber rank)
      (GeometricBallSmoothEquation.patch G c D.ball.index D.ball.inside)).continuous.comp hn))

theorem energy_continuous : Continuous (energy G c u v hT cap point data) :=
  continuous_finsetSum Finset.univ (fun a _ => localEnergy_continuous G c u v hT cap point data a)

variable (hcap : ∀ i,0<cap i)
local notation "selected" => GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV

def selectedEnergy : ℝ → ℝ := energy G c u v hT cap
  (Subtype.val : GeometricFiniteTemporalCutoffCover.indices G c u v hT cap hcap orbitU orbitV → M) selected

def selectedDissipation : ℝ → ℝ := dissipation G c u v hT cap
  (Subtype.val : GeometricFiniteTemporalCutoffCover.indices G c u v hT cap hcap orbitU orbitV → M) selected

def selectedGradientSum : ℝ → ℝ := gradientSum G c u v hT cap
  (Subtype.val : GeometricFiniteTemporalCutoffCover.indices G c u v hT cap hcap orbitU orbitV → M) selected

def selectedError (ε t : ℝ) : ℝ := ∑ a : GeometricFiniteTemporalCutoffCover.indices G c u v hT cap hcap orbitU orbitV,
  localError G c u v hT cap
    (Subtype.val : GeometricFiniteTemporalCutoffCover.indices G c u v hT cap hcap orbitU orbitV → M) selected
    orbitU orbitV ε a t

/-- Literal specialization to the existing selected cutoff/output family. -/
theorem selected_energy_le {ε : ℝ} (hε : 0<ε) {t : ℝ} (ht : t∈Icc 0 T) :
    selectedEnergy G c u v hT cap orbitU orbitV hcap t+
      (∫ τ in Icc 0 t,selectedDissipation G c u v hT cap orbitU orbitV hcap τ)≤
    leadingParameter G c ε*(∫ τ in Icc 0 t,selectedGradientSum G c u v hT cap orbitU orbitV hcap τ)+
      selectedError G c u v hT cap orbitU orbitV hcap ε t :=
  energy_le G c u v hT cap
    (Subtype.val : GeometricFiniteTemporalCutoffCover.indices G c u v hT cap hcap orbitU orbitV → M) selected
    orbitU orbitV hε ht

end
end YangMillsUniqueness.Geometry.GeometricFiniteHodgeEnergy


