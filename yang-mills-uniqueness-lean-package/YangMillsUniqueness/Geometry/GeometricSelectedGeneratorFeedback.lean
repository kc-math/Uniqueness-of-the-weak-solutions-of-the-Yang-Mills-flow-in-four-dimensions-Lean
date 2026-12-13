import YangMillsUniqueness.Geometry.GeometricSelectedOverlapGeneratorSource
import YangMillsUniqueness.Geometry.GeometricNativeGeneratorFeedback

/-! The literal finite native feedback is a genuinely small-in-time
coefficient times the SAME selected generator-gradient integral. -/
namespace YangMillsUniqueness.Geometry.GeometricSelectedGeneratorFeedback
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞)≤4) := ⟨by norm_num⟩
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

local notation "J" => GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV
local notation "selected" => GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV
local notation "Gsum" => GeometricFiniteHodgeEnergy.selectedGradientSum G c u v hT cap orbitU orbitV hcap

variable (a : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)
variable (iX : Index G c) {bX : Domain} {rX : ℝ}
  (hBX : ball bX rX⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) iX).U)
  {PX : DiscreteRelativeGenerator.Node G bX rX}
  (OX : GeometricBallTemporalCoulomb.Output G c iX hBX v hT PX)

variable (b : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)
  (hne : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV
    (GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV a) b).Nonempty)
local notation "o" => GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV (selected a) b hne
local notation "hwL" => GeometricNativeOverlapWindow.left_image_subset G c u v hT cap hcap orbitU orbitV (selected a) b hne
local notation "flow" => GeometricSelectedCompactOverlap.flow G c u v
local notation "UL" => GeometricPointDataWeightedEnergy.outputs G c u v hT cap (selected b)
local notation "OF" => GeometricPointDataWeightedEnergy.orbits G c u v orbitU orbitV

def factor : ℝ := 64*GeometricNativeCurvatureCoveredEnergy.inverseWeight G c u v hT cap hcap orbitU orbitV
  (selected a) b hne*GeometricSelectedOverlapGeneratorSource.constant G c u v hT cap hcap orbitU orbitV a b hne

theorem factor_nonneg : 0≤factor G c u v hT cap hcap orbitU orbitV a b hne :=
  mul_nonneg (mul_nonneg (by norm_num)
    (GeometricNativeCurvatureCoveredEnergy.inverseWeight_nonneg G c u v hT cap hcap orbitU orbitV (selected a) b hne))
    (GeometricSelectedOverlapGeneratorSource.constant_nonneg G c u v hT cap hcap orbitU orbitV a b hne)

def density (t : ℝ) : ℝ := t*GeometricNativeGeneratorFeedback.overlapCoefficient G c u v hT cap hcap
  orbitU orbitV (selected a) iX hBX OX b hne t

theorem density_nonneg {t : ℝ} (ht : 0≤t) :
    0≤density G c u v hT cap hcap orbitU orbitV a iX hBX OX b hne t :=
  mul_nonneg ht (GeometricGeneratorValueErrorTime.coupledCoefficient_nonneg G c o
    (selected b).ball.inside hwL flow UL OF (selected b).ball.positive iX hBX OX t)

def mass (t : ℝ) : ℝ := ∫ s in Icc 0 t,density G c u v hT cap hcap orbitU orbitV a iX hBX OX b hne s

theorem mass_nonneg (t : ℝ) : 0≤mass G c u v hT cap hcap orbitU orbitV a iX hBX OX b hne t := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact density_nonneg G c u v hT cap hcap orbitU orbitV a iX hBX OX b hne hs.1

def betaPiece (t : ℝ) : ℝ := if h : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap
  orbitU orbitV (selected a) b).Nonempty then factor G c u v hT cap hcap orbitU orbitV a b h*
    mass G c u v hT cap hcap orbitU orbitV a iX hBX OX b h t else 0

def beta (t : ℝ) : ℝ := ∑ k : J,betaPiece G c u v hT cap hcap orbitU orbitV a iX hBX OX k t

theorem beta_nonneg (t : ℝ) : 0≤beta G c u v hT cap hcap orbitU orbitV a iX hBX OX t := by
  apply Finset.sum_nonneg
  intro k _
  by_cases h : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV (selected a) k).Nonempty
  · rw [betaPiece,dite_eq_left h]
    exact mul_nonneg (factor_nonneg G c u v hT cap hcap orbitU orbitV a k h)
      (mass_nonneg G c u v hT cap hcap orbitU orbitV a iX hBX OX k h t)
  · rw [betaPiece,dite_eq_right h]

theorem beta_initial : beta G c u v hT cap hcap orbitU orbitV a iX hBX OX 0=0 := by
  simp [beta,betaPiece,mass]

theorem budget_le_beta {t : ℝ} (ht : t∈Icc 0 T) :
    GeometricNativeGeneratorFeedback.budget G c u v hT cap hcap orbitU orbitV (selected a) iX hBX OX t≤
      beta G c u v hT cap hcap orbitU orbitV a iX hBX OX t*(∫ s in Icc 0 t,Gsum s) := by
  change (∑ k : J,GeometricNativeGeneratorFeedback.pieceBudget G c u v hT cap hcap orbitU orbitV
    (selected a) iX hBX OX k t)≤_
  rw [beta,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  by_cases h : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV (selected a) k).Nonempty
  · simp only [GeometricNativeGeneratorFeedback.pieceBudget,betaPiece,dite_eq_left h]
    have hp := GeometricSelectedOverlapGeneratorSource.source_integral_le G c u v hT cap hcap orbitU orbitV a k h ht
    have hm := mass_nonneg G c u v hT cap hcap orbitU orbitV a iX hBX OX k h t
    have hw : 0≤64*GeometricNativeCurvatureCoveredEnergy.inverseWeight G c u v hT cap hcap orbitU orbitV (selected a) k h :=
      mul_nonneg (by norm_num) (GeometricNativeCurvatureCoveredEnergy.inverseWeight_nonneg G c u v hT cap hcap orbitU orbitV (selected a) k h)
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hw) hm
    change (64*GeometricNativeCurvatureCoveredEnergy.inverseWeight G c u v hT cap hcap orbitU orbitV (selected a) k h)*
      (∫ s in Icc 0 t,GeometricSelectedOverlapGeneratorSource.source G c u v hT cap hcap orbitU orbitV a k h s)*
        mass G c u v hT cap hcap orbitU orbitV a iX hBX OX k h t≤_
    exact he.trans_eq (by unfold factor;ring)
  · simp only [GeometricNativeGeneratorFeedback.pieceBudget,betaPiece,dite_eq_right h,zero_mul,le_refl]

variable (hJoint : UniformParentJointSourceRealization.Joint G c u v orbitU orbitV)

include hJoint in
theorem density_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (density G c u v hT cap hcap orbitU orbitV a iX hBX OX b hne) (Icc 0 τ) volume :=
  GeometricGeneratorValueErrorTime.weighted_coupledCoefficient_integrable G c o (selected b).ball.inside hwL
    flow UL OF (selected b).ball.positive hJoint iX hBX OX hτ0 hτT

include hJoint in
theorem mass_continuousOn {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    ContinuousOn (mass G c u v hT cap hcap orbitU orbitV a iX hBX OX b hne) (Icc 0 τ) :=
  intervalIntegral.continuousOn_primitive_Icc
    (density_integrable G c u v hT cap hcap orbitU orbitV a iX hBX OX b hne hJoint hτ0 hτT)

include hJoint in
theorem betaPiece_continuousOn {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    ContinuousOn (betaPiece G c u v hT cap hcap orbitU orbitV a iX hBX OX b) (Icc 0 τ) := by
  by_cases h : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV (selected a) b).Nonempty
  · have he : betaPiece G c u v hT cap hcap orbitU orbitV a iX hBX OX b=
        fun t=>factor G c u v hT cap hcap orbitU orbitV a b h*mass G c u v hT cap hcap orbitU orbitV a iX hBX OX b h t := by
      funext t
      exact dite_eq_left h
    rw [he]
    exact continuousOn_const.mul (mass_continuousOn G c u v hT cap hcap orbitU orbitV a iX hBX OX b h hJoint hτ0 hτT)
  · have he : betaPiece G c u v hT cap hcap orbitU orbitV a iX hBX OX b=(fun _ : ℝ=>0) := by
      funext t
      exact dite_eq_right h
    rw [he]
    exact continuousOn_const

include hJoint in
theorem beta_continuousOn {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    ContinuousOn (beta G c u v hT cap hcap orbitU orbitV a iX hBX OX) (Icc 0 τ) :=
  continuousOn_finsetSum Finset.univ (fun k _=>
    betaPiece_continuousOn G c u v hT cap hcap orbitU orbitV a iX hBX OX k hJoint hτ0 hτT)

include hJoint in
theorem beta_tendsto_zero :
    Tendsto (beta G c u v hT cap hcap orbitU orbitV a iX hBX OX) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hp : 0<T/2 := half_pos hT
  have hq : T/2<T := by linarith
  have hc := (beta_continuousOn G c u v hT cap hcap orbitU orbitV a iX hBX OX hJoint hp hq) 0 ⟨le_rfl,hp.le⟩
  have hl : Tendsto (beta G c u v hT cap hcap orbitU orbitV a iX hBX OX) (𝓝[Icc 0 (T/2)] 0) (𝓝 0) := by
    simpa only [ContinuousWithinAt,beta_initial] using hc
  rw [nhdsWithin_Icc_eq_nhdsGE hp] at hl
  exact hl.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

include hJoint in
theorem weightedError_integral_le_beta {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    (∫ s in Icc 0 t,GeometricNativeGeneratorFeedback.weightedError G c u v hT cap hcap orbitU orbitV
      (selected a) iX hBX OX s)≤
      beta G c u v hT cap hcap orbitU orbitV a iX hBX OX t*(∫ s in Icc 0 t,Gsum s) :=
  (GeometricNativeGeneratorFeedback.weightedError_integral_le G c u v hT cap hcap orbitU orbitV
    (selected a) iX hBX OX hJoint hτ0 hτT ht).trans
    (budget_le_beta G c u v hT cap hcap orbitU orbitV a iX hBX OX ⟨ht.1,ht.2.trans hτT.le⟩)

include hJoint in
theorem weighted_nativeEnergy_integral_le_beta {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    (∫ s in Icc 0 t,GeometricNativeGeneratorFeedback.coefficient G c v hT iX hBX OX s*
      GeometricNativeCurvatureCoveredTime.nativeEnergy G c u v hT cap (selected a) s)≤
      GeometricNativeCurvatureCoveredEnergy.constant G c u v hT cap hcap orbitU orbitV (selected a)*
        (∫ s in Icc 0 t,GeometricNativeGeneratorFeedback.coefficient G c v hT iX hBX OX s*
          GeometricFiniteHodgeEnergy.selectedEnergy G c u v hT cap orbitU orbitV hcap s)+
      beta G c u v hT cap hcap orbitU orbitV a iX hBX OX t*(∫ s in Icc 0 t,Gsum s) :=
  (GeometricNativeGeneratorFeedback.weighted_nativeEnergy_integral_le G c u v hT cap hcap orbitU orbitV
    (selected a) iX hBX OX hJoint hτ0 hτT ht).trans
    (add_le_add_right (budget_le_beta G c u v hT cap hcap orbitU orbitV a iX hBX OX
      ⟨ht.1,ht.2.trans hτT.le⟩) _)

end
end YangMillsUniqueness.Geometry.GeometricSelectedGeneratorFeedback
