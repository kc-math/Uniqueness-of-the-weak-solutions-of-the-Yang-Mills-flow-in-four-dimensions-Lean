import YangMillsUniqueness.Geometry.GeometricSecondCausalEnergyInequality
import YangMillsUniqueness.Geometry.GeometricFirstCausalYoungChoice
import YangMillsUniqueness.Geometry.GeometricSelectedZeroRecovery
import YangMillsUniqueness.Geometry.GeometricSelectedGeneratorZero
import YangMillsUniqueness.Analysis.CausalIntegralUniqueness

/-! The two ACTUAL geometric inequalities instantiate scalar uniqueness
on every strict prefix.  Both history costs remain.  Inputs are the
already-realized Model flows and their actual proper smooth orbits. -/
namespace YangMillsUniqueness.Geometry.GeometricCausalComparisonClosure
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (cap : Index G c→ℝ) (hcap : ∀ i,0<cap i)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
  (hJoint : UniformParentJointSourceRealization.Joint G c u v orbitU orbitV)
local notation "J" => GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV
local notation "selected" => GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV
local notation "pt" => (Subtype.val : J→M)
local notation "E" => GeometricFiniteHodgeEnergy.selectedEnergy G c u v hT cap orbitU orbitV hcap
local notation "D" => GeometricFiniteHodgeEnergy.selectedDissipation G c u v hT cap orbitU orbitV hcap
local notation "H" => GeometricSelectedDerivativeEndpointCausal.history G c u v hT cap hcap orbitU orbitV
local notation "K" => GeometricSecondCausalEnergyInequality.constant G c u v hT cap hcap orbitU orbitV
local notation "Y₀" => GeometricFirstCausalYoungChoice.energyCoefficient G c u v hT cap hcap orbitU orbitV K
local notation "Y₁" => GeometricSecondCausalEnergyInequality.energyCoefficient G c u v hT cap hcap orbitU orbitV
local notation "Z₀" => GeometricFirstCausalEnergyInequality.historyCoefficient G c u v hT cap hcap orbitU orbitV
local notation "Z₁" => GeometricSecondCausalEnergyInequality.historyCoefficient G c u v hT cap hcap orbitU orbitV

include hJoint in
theorem energy_history_zero_on_prefix {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    (∀ t∈Icc 0 τ,E t=0) ∧ (∀ t∈Icc 0 τ,H t=0) := by
  have hs : Icc (0 : ℝ) τ⊆Icc 0 T := Icc_subset_Icc_right hτT.le
  have hK := GeometricSecondCausalEnergyInequality.one_le_constant G c u v hT cap hcap orbitU orbitV
  exact CausalIntegralUniqueness.eq_zero_of_coupled_prefix
    («K» := K) (α := GeometricFiniteHodgeEnergy.leadingParameter G c (GeometricFirstCausalYoungChoice.epsilon G c K))
    («E» := E) («H» := H) («D» := D) («Y₀» := Y₀) («Y₁» := Y₁) («Z₀» := Z₀) («Z₁» := Z₁)
    hτ0.le hK (GeometricFirstCausalYoungChoice.absorption_le G c hK)
    ((GeometricFiniteHodgeEnergy.energy_continuous G c u v hT cap pt selected).continuousOn.mono hs)
    ((GeometricSelectedDerivativeEndpointCausal.history_continuousOn G c u v hT cap hcap orbitU orbitV).mono hs)
    (fun t _=>GeometricFiniteHodgeEnergy.energy_nonneg G c u v hT cap pt selected t)
    (fun t _=>GeometricSelectedDerivativeEndpointCausal.history_nonneg G c u v hT cap hcap orbitU orbitV t)
    (fun t _=>GeometricFirstCausalYoungChoice.energyCoefficient_nonneg G c u v hT cap hcap orbitU orbitV hK t)
    (fun t _=>GeometricSecondCausalEnergyInequality.energyCoefficient_nonneg G c u v hT cap hcap orbitU orbitV t)
    (fun _ ht=>GeometricFirstCausalYoungChoice.historyCoefficient_nonneg G c u v hT cap hcap orbitU orbitV ht.1)
    (fun _ ht=>GeometricSecondCausalEnergyInequality.historyCoefficient_nonneg G c u v hT cap hcap orbitU orbitV ht.1)
    ((GeometricFirstCausalYoungChoice.energyCoefficient_integrable G c u v hT cap hcap orbitU orbitV K).mono_set hs)
    ((GeometricSecondCausalEnergyInequality.energyCoefficient_integrable G c u v hT cap hcap orbitU orbitV).mono_set hs)
    (GeometricFirstCausalYoungChoice.historyCoefficient_integrable G c u v hT cap hcap orbitU orbitV hJoint hτ0 hτT)
    (GeometricSecondCausalEnergyInequality.historyCoefficient_integrable G c u v hT cap hcap orbitU orbitV hJoint hτ0 hτT)
    (fun _ ht=>GeometricFirstCausalYoungChoice.first_coupled_inequality G c u v hT cap hcap orbitU orbitV hJoint hK hτ0 hτT ht)
    (fun _ ht=>GeometricSecondCausalEnergyInequality.second_coupled_inequality G c u v hT cap hcap orbitU orbitV hJoint hτ0 hτT ht)

include hJoint in
theorem energy_history_zero {t : ℝ} (ht : t∈Ico 0 T) : E t=0 ∧ H t=0 := by
  let τ := (t+T)/2
  have hτ0 : 0<τ := by dsimp only [τ];linarith [ht.1]
  have hτT : τ<T := by dsimp only [τ];linarith [ht.2]
  have htτ : t∈Icc 0 τ := ⟨ht.1,by dsimp only [τ];linarith [ht.2]⟩
  have h := energy_history_zero_on_prefix G c u v hT cap hcap orbitU orbitV hJoint hτ0 hτT
  exact ⟨h.1 t htτ,h.2 t htτ⟩

include hJoint in
theorem node_connection_eq_on_prefix (a : J) {τ t : ℝ}
    (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    ((selected a).pair.left.node (projIcc 0 T hT.le t)).connection=
      ((selected a).pair.right.node (projIcc 0 T hT.le t)).connection := by
  have h := energy_history_zero_on_prefix G c u v hT cap hcap orbitU orbitV hJoint hτ0 hτT
  exact GeometricSelectedZeroRecovery.node_connection_eq G c u v hT cap hcap orbitU orbitV a
    ⟨ht.1,ht.2.trans hτT.le⟩ (h.1 t ht) (h.2 t ht)

include hJoint in
theorem sigma_eq_zero_on_prefix (a : J) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    ∀ᵐ t∂volume.restrict (Ioo 0 τ),
      ConstructedGeneratorDifferenceFields.sigma (selected a).pair.left (selected a).pair.right t=0 := by
  have h := energy_history_zero_on_prefix G c u v hT cap hcap orbitU orbitV hJoint hτ0 hτT
  exact GeometricSelectedGeneratorZero.sigma_eq_zero_of_history_zero G c u v hT cap hcap orbitU orbitV a hτT.le
    (h.2 τ ⟨hτ0.le,le_rfl⟩)

end
end YangMillsUniqueness.Geometry.GeometricCausalComparisonClosure
