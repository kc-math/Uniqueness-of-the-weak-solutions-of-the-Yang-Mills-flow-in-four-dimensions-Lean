import YangMillsUniqueness.Geometry.GlobalSmoothSourceLocalization
import YangMillsUniqueness.Geometry.GeometricAuxiliaryFirstWeightedTrace
import YangMillsUniqueness.Geometry.UniformParentWeightedCurvatureEstimate
import YangMillsUniqueness.Geometry.UniformParentWeightedCriticalCoefficient

/-! Actual globally represented sources realize the SAME canonical local
joint images and the existing weighted global curvature energies. The
existence of these global witnesses for the original Struwe class is not
asserted here. No local orbit, jointness or PDE estimate is a premise. -/
namespace YangMillsUniqueness.Geometry.GlobalSourceWeightedRealization
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {T : ℝ} {z : Initial G c}

/-- A fixed GLOBAL proper gauge and an actual jointly smooth global
source representing the physical connection by the inverse affine action. -/
structure Witness (u : Model.StruweTemporalSolution (setting G c) z T) where
  gauge : CocycleProperH1Gauge.Space G c
  source : ℝ → Test G c
  source_eq : ∀ t∈Ioo 0 T,
    CocycleInverseAffineGaugeAction.deviation G c gauge
      (CocycleInverseAffineGaugeAction.physicalDeviation G c ((setting G c).coefficient (u.connection t)))=
        CocycleSmoothDeviationCoordinates.ambient G c (source t)
  joint : GlobalSmoothSourceLocalization.Joint G c source (Ioo 0 T)

variable (u : Model.StruweTemporalSolution (setting G c) z T) (U : Witness G c u)
  (hT : 0<T) {σ : ℝ} (hσ0 : 0<σ) (hσT : σ<T)

/-- The orbit is constructed from the literal GLOBAL source identity. -/
def prefixOrbit (i : Index G c) : GeometricFiniteTemporalCutoffCover.SmoothOrbit G c
    (u.restrictTime hT ⟨hσ0.le,hσT.le⟩) i :=
  GlobalSmoothSourceLocalization.orbit G c u U.gauge U.source U.source_eq hT hσ0.le hσT i

theorem prefixOrbit_image (i : Index G c) (t : ℝ) :
    (prefixOrbit G c u U hT hσ0 hσT i).image t=
      CocycleSmoothDeviationCoordinates.image G c (U.source t) i := rfl

theorem prefixOrbit_joint (i : Index G c) (j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : ℝ×Domain => (prefixOrbit G c u U hT hσ0 hσT i).image w.1 w.2 j)
      (Ioo 0 σ×ˢ(prefixOrbit G c u U hT hσ0 hσT i).smoothDomain) :=
  GlobalSmoothSourceLocalization.orbit_joint G c u U.gauge U.source U.source_eq
    hT hσ0.le hσT U.joint i j

variable (v : Model.StruweTemporalSolution (setting G c) z T) (V : Witness G c v)
local notation "u₀" => u.restrictTime hT (And.intro (le_of_lt hσ0) (le_of_lt hσT))
local notation "v₀" => v.restrictTime hT (And.intro (le_of_lt hσ0) (le_of_lt hσT))
local notation "orbitU" => prefixOrbit G c u U hT hσ0 hσT
local notation "orbitV" => prefixOrbit G c v V hT hσ0 hσT
local notation "δ" => UniformParentCurvatureReactionThreshold.delta G c
local notation "hδ" => UniformParentCurvatureReactionThreshold.delta_pos G c

/-- The actual paired canonical joint property follows from the two
global Hom-bundle sources; it is not supplied as a local contract. -/
theorem paired_joint : UniformParentJointSourceRealization.Joint G c u₀ v₀ orbitU orbitV := by
  intro k i j
  cases k with
  | false => exact prefixOrbit_joint G c u U hT hσ0 hσT i j
  | true => exact prefixOrbit_joint G c v V hT hσ0 hσT i j

def firstEnergy (k : Bool) (t : ℝ) : ℝ :=
  GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy G c δ hδ u₀ v₀ hσ0 orbitU orbitV k t

def secondEnergy (k : Bool) (t : ℝ) : ℝ :=
  GeometricAuxiliaryIntrinsicScalarTime.globalSecondEnergy G c δ hδ u₀ v₀ hσ0 orbitU orbitV k t

def auxiliaryCoefficient (k : Bool) (t : ℝ) : ℝ :=
  GeometricAuxiliaryCriticalCoefficient.auxiliaryCriticalCoefficient G c δ hδ u₀ v₀ hσ0 orbitU orbitV k t

local notation "Y" => firstEnergy G c u U hT hσ0 hσT v V
local notation "Z" => secondEnergy G c u U hT hσ0 hσT v V
local notation "K" => auxiliaryCoefficient G c u U hT hσ0 hσT v V

theorem first_integrable (k : Bool) : IntegrableOn (Y k) (Icc 0 σ) volume :=
  GeometricAuxiliaryFirstEnergyIntegrable.globalFirstEnergy_integrable G c u₀ v₀ hσ0 orbitU orbitV δ hδ k

theorem weighted_first_integrable (k : Bool) :
    IntegrableOn (fun t => t*Y k t) (Icc 0 σ) volume :=
  GeometricAuxiliaryFirstEnergyIntegrable.weighted_globalFirstEnergy_integrable
    G c u₀ v₀ hσ0 orbitU orbitV δ hδ k

theorem first_weighted_trace_zero (k : Bool) {τ : ℝ} (hτ0 : 0<τ) (hτσ : τ<σ) :
    Tendsto (fun t => t*Y k t) (𝓝[Icc 0 τ] 0) (𝓝 0) :=
  GeometricAuxiliaryFirstWeightedTrace.global_weighted_trace_zero G c u₀ v₀ hσ0 orbitU orbitV
    (prefixOrbit_joint G c u U hT hσ0 hσT) (prefixOrbit_joint G c v V hT hσ0 hσT) δ hδ k hτ0 hτσ

theorem weighted_second_integrable (k : Bool) {τ : ℝ} (hτ0 : 0<τ) (hτσ : τ<σ) :
    IntegrableOn (fun t => t*Z k t) (Icc 0 τ) volume :=
  UniformParentWeightedCurvatureEstimate.weighted_second_integrable G c u₀ v₀ hσ0 orbitU orbitV
    (paired_joint G c u U hT hσ0 hσT v V) k hτ0 hτσ

theorem weighted_auxiliary_integrable (k : Bool) {τ : ℝ} (hτ0 : 0<τ) (hτσ : τ<σ) :
    IntegrableOn (fun t => t*K k t) (Icc 0 τ) volume :=
  UniformParentWeightedCriticalCoefficient.weighted_coefficient_integrable G c u₀ v₀ hσ0 orbitU orbitV
    (paired_joint G c u U hT hσ0 hσT v V) k hτ0 hτσ

theorem weighted_auxiliary_pair_integrable {τ : ℝ} (hτ0 : 0<τ) (hτσ : τ<σ) :
    IntegrableOn (fun t => t*(K false t+K true t)) (Icc 0 τ) volume :=
  UniformParentWeightedCriticalCoefficient.weighted_pair_integrable G c u₀ v₀ hσ0 orbitU orbitV
    (paired_joint G c u U hT hσ0 hσT v V) hτ0 hτσ

end
end YangMillsUniqueness.Geometry.GlobalSourceWeightedRealization
