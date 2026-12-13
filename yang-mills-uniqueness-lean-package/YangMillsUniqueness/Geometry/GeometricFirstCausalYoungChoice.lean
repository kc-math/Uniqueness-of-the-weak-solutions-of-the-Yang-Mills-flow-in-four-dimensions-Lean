import YangMillsUniqueness.Geometry.GeometricFirstCausalEnergyInequality

/-! The free Young parameter is chosen AFTER the fixed geometric
comparison constant K. No cap, curvature threshold or selected family
is reselected. This packages only the actual FIRST inequality. -/
namespace YangMillsUniqueness.Geometry.GeometricFirstCausalYoungChoice
noncomputable section
open Bundle Manifold MeasureTheory Set Spatial
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

variable {rank : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

/-- The only free parameter; it depends on fixed parent geometry and K. -/
def epsilon (K : ℝ) : ℝ := (GeometricFiniteHodgeEnergy.parentGeneratorSum G c+1)/(2*K)

theorem epsilon_pos {K : ℝ} (hK : 1≤K) : 0<epsilon G c K := by
  have hC := GeometricFiniteHodgeEnergy.parentGeneratorSum_nonneg G c
  have hK0 : 0<K := lt_of_lt_of_le zero_lt_one hK
  unfold epsilon
  positivity

theorem leadingParameter_eq {K : ℝ} (hK : 1≤K) :
    GeometricFiniteHodgeEnergy.leadingParameter G c (epsilon G c K)=1/(2*K) := by
  have hC : GeometricFiniteHodgeEnergy.parentGeneratorSum G c+1≠0 :=
    ne_of_gt (by have h:=GeometricFiniteHodgeEnergy.parentGeneratorSum_nonneg G c;linarith)
  have hK0 : K≠0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hK)
  unfold GeometricFiniteHodgeEnergy.leadingParameter epsilon
  field_simp

theorem absorption_eq {K : ℝ} (hK : 1≤K) :
    K*GeometricFiniteHodgeEnergy.leadingParameter G c (epsilon G c K)=1/2 := by
  rw [leadingParameter_eq G c hK]
  have hK0 : K≠0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hK)
  field_simp

theorem absorption_le {K : ℝ} (hK : 1≤K) :
    K*GeometricFiniteHodgeEnergy.leadingParameter G c (epsilon G c K)≤1/2 :=
  (absorption_eq G c hK).le

theorem exists_positive_parameter {K : ℝ} (hK : 1≤K) :
    ∃ ε : ℝ,0<ε ∧ K*GeometricFiniteHodgeEnergy.leadingParameter G c ε≤1/2 :=
  ⟨epsilon G c K,epsilon_pos G c hK,absorption_le G c hK⟩

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (cap : Index G c→ℝ) (hcap : ∀ i,0<cap i)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
local notation "E" => GeometricFiniteHodgeEnergy.selectedEnergy G c u v hT cap orbitU orbitV hcap
local notation "D" => GeometricFiniteHodgeEnergy.selectedDissipation G c u v hT cap orbitU orbitV hcap
local notation "H" => GeometricSelectedDerivativeEndpointCausal.history G c u v hT cap hcap orbitU orbitV
local notation "Z" => GeometricFirstCausalEnergyInequality.historyCoefficient G c u v hT cap hcap orbitU orbitV

/-- Actual energy coefficient, including the retained fifth local term. -/
def energyCoefficient (K : ℝ) (t : ℝ) : ℝ :=
  GeometricFirstCausalEnergyInequality.energyCoefficient G c u v hT cap hcap orbitU orbitV (epsilon G c K) t

theorem energyCoefficient_nonneg {K : ℝ} (hK : 1≤K) (t : ℝ) :
    0≤energyCoefficient G c u v hT cap hcap orbitU orbitV K t :=
  GeometricFirstCausalEnergyInequality.energyCoefficient_nonneg G c u v hT cap hcap orbitU orbitV
    (epsilon G c K) (epsilon_pos G c hK) t

theorem energyCoefficient_integrable (K : ℝ) : IntegrableOn
    (energyCoefficient G c u v hT cap hcap orbitU orbitV K) (Icc 0 T) volume :=
  GeometricFirstCausalEnergyInequality.energyCoefficient_integrable G c u v hT cap hcap orbitU orbitV
    (epsilon G c K)

theorem energyProduct_integrable (K : ℝ) : IntegrableOn
    (fun t=>energyCoefficient G c u v hT cap hcap orbitU orbitV K t*E t) (Icc 0 T) volume :=
  (energyCoefficient_integrable G c u v hT cap hcap orbitU orbitV K).mul_continuousOn
    (GeometricFiniteHodgeEnergy.energy_continuous G c u v hT cap Subtype.val
      (GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV)).continuousOn isCompact_Icc

theorem historyCoefficient_nonneg {t : ℝ} (ht : 0≤t) : 0≤Z t :=
  GeometricFirstCausalEnergyInequality.historyCoefficient_nonneg G c u v hT cap hcap orbitU orbitV ht

variable (hJoint : UniformParentJointSourceRealization.Joint G c u v orbitU orbitV)

include hJoint in
theorem historyCoefficient_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn Z (Icc 0 τ) volume :=
  GeometricFirstCausalEnergyInequality.historyCoefficient_integrable G c u v hT cap hcap orbitU orbitV
    hJoint hτ0 hτT

include hJoint in
theorem historyProduct_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t=>Z t*H t) (Icc 0 τ) volume :=
  (historyCoefficient_integrable G c u v hT cap hcap orbitU orbitV hJoint hτ0 hτT).mul_continuousOn
    ((GeometricSelectedDerivativeEndpointCausal.history_continuousOn G c u v hT cap hcap orbitU orbitV).mono
      (Icc_subset_Icc_right hτT.le)) isCompact_Icc

include hJoint in
/-- The actual FIRST inequality for the chosen parameter on the SAME
fixed selected family. Both energy and current-history integrals remain. -/
theorem first_coupled_inequality {K : ℝ} (hK : 1≤K) {τ t : ℝ}
    (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    E t+(∫ s in Icc 0 t,D s)≤
      GeometricFiniteHodgeEnergy.leadingParameter G c (epsilon G c K)*H t+
        (∫ s in Icc 0 t,energyCoefficient G c u v hT cap hcap orbitU orbitV K s*E s)+
        ∫ s in Icc 0 t,Z s*H s :=
  GeometricFirstCausalEnergyInequality.first_coupled_inequality G c u v hT cap hcap orbitU orbitV
    (epsilon G c K) hJoint (epsilon_pos G c hK) hτ0 hτT ht

end
end YangMillsUniqueness.Geometry.GeometricFirstCausalYoungChoice
