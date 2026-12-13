import YangMillsUniqueness.Geometry.GeometricFirstEnergyNativeRemainders
import YangMillsUniqueness.Geometry.GeometricSelectedNativeCausalValue
import YangMillsUniqueness.Geometry.GeometricWeightedCriticalProduct

/-! The literal first-four remainder weight multiplies the SAME native
value error. The causal history is retained and each coefficient has
proved strict-prefix L1, including the actual forcing-square weight. -/
namespace YangMillsUniqueness.Geometry.GeometricFirstEnergyCausalFeedback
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
local notation "J" => GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV
local notation "selected" => GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV
local notation "H" => GeometricSelectedDerivativeEndpointCausal.history G c u v hT cap hcap orbitU orbitV
local notation "flow" => GeometricSelectedCompactOverlap.flow G c u v
local notation "OF" => GeometricPointDataWeightedEnergy.orbits G c u v orbitU orbitV
variable (a : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)

def weight : ℝ→ℝ := GeometricFirstEnergyNativeRemainders.pointWeight G c u v cap
  (Subtype.val : J→M) selected orbitU orbitV a

theorem weight_nonneg (t : ℝ) : 0≤weight G c u v hT cap hcap orbitU orbitV a t :=
  GeometricFirstEnergyNativeRemainders.weight_nonneg G c (selected a).ball.index (selected a).ball.inside
    u v (selected a).pair.left (selected a).pair.right (selected a).datum
    (GeometricFiniteHodgeEnergy.positiveRight G c u v hT cap (Subtype.val : J→M) selected orbitU orbitV a)
    (selected a).ball.positive t

theorem weight_integrable : IntegrableOn (weight G c u v hT cap hcap orbitU orbitV a) (Icc 0 T) volume :=
  GeometricFirstEnergyNativeRemainders.pointWeight_integrable G c u v cap (Subtype.val : J→M) selected orbitU orbitV a

def pieceCoefficient (b : J) (t : ℝ) : ℝ := weight G c u v hT cap hcap orbitU orbitV a t*
  GeometricSelectedNativeCausalValue.pieceCoefficient G c u v hT cap hcap orbitU orbitV a b t

def coefficient (t : ℝ) : ℝ := weight G c u v hT cap hcap orbitU orbitV a t*
  GeometricSelectedNativeCausalValue.coefficient G c u v hT cap hcap orbitU orbitV a t

theorem coefficient_eq_sum (t : ℝ) : coefficient G c u v hT cap hcap orbitU orbitV a t=
    ∑ b : J,pieceCoefficient G c u v hT cap hcap orbitU orbitV a b t := by
  simp only [coefficient,GeometricSelectedNativeCausalValue.coefficient,pieceCoefficient,Finset.mul_sum]

theorem pieceCoefficient_nonneg (b : J) {t : ℝ} (ht : 0≤t) :
    0≤pieceCoefficient G c u v hT cap hcap orbitU orbitV a b t :=
  mul_nonneg (weight_nonneg G c u v hT cap hcap orbitU orbitV a t)
    (GeometricSelectedNativeCausalValue.pieceCoefficient_nonneg G c u v hT cap hcap orbitU orbitV a b ht)

theorem coefficient_nonneg {t : ℝ} (ht : 0≤t) :
    0≤coefficient G c u v hT cap hcap orbitU orbitV a t :=
  mul_nonneg (weight_nonneg G c u v hT cap hcap orbitU orbitV a t)
    (GeometricSelectedNativeCausalValue.coefficient_nonneg G c u v hT cap hcap orbitU orbitV a ht)

theorem weightedError_le_causal {t : ℝ} (ht : t∈Icc 0 T) :
    weight G c u v hT cap hcap orbitU orbitV a t*
      GeometricNativeCurvatureCoveredEnergy.error G c u v hT cap hcap orbitU orbitV (selected a) t≤
        coefficient G c u v hT cap hcap orbitU orbitV a t*H t :=
  (mul_le_mul_of_nonneg_left
    (GeometricSelectedNativeCausalValue.error_le_causal G c u v hT cap hcap orbitU orbitV a ht)
    (weight_nonneg G c u v hT cap hcap orbitU orbitV a t)).trans_eq (mul_assoc _ _ _).symm

theorem weighted_nativeEnergy_le_causal {t : ℝ} (ht : t∈Icc 0 T) :
    weight G c u v hT cap hcap orbitU orbitV a t*
      GeometricNativeCurvatureCoveredTime.nativeEnergy G c u v hT cap (selected a) t≤
        GeometricNativeCurvatureCoveredEnergy.constant G c u v hT cap hcap orbitU orbitV (selected a)*
          (weight G c u v hT cap hcap orbitU orbitV a t*
            GeometricFiniteHodgeEnergy.selectedEnergy G c u v hT cap orbitU orbitV hcap t)+
          coefficient G c u v hT cap hcap orbitU orbitV a t*H t :=
  (mul_le_mul_of_nonneg_left
    (GeometricSelectedNativeCausalValue.nativeEnergy_le_causal G c u v hT cap hcap orbitU orbitV a ht)
    (weight_nonneg G c u v hT cap hcap orbitU orbitV a t)).trans_eq (by dsimp only [coefficient];ring)

variable (hJoint : UniformParentJointSourceRealization.Joint G c u v orbitU orbitV)
section Pair
variable (b : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)
  (hne : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV
    (GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV a) b).Nonempty)
local notation "o" => GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV (selected a) b hne
local notation "hwL" => GeometricNativeOverlapWindow.left_image_subset G c u v hT cap hcap orbitU orbitV (selected a) b hne
local notation "wL" => BundleOverlapWeakH1.leftWindow2 o
local notation "iw" => GeometricNativeCurvatureCoveredEnergy.inverseWeight G c u v hT cap hcap orbitU orbitV (selected a) b hne
local notation "Cs" => GeometricSelectedOverlapGeneratorSource.constant G c u v hT cap hcap orbitU orbitV a b hne

def pieceBound {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) : ℝ := 64*iw*Cs*
  GeometricWeightedCriticalProduct.weightedBound G c u v hT orbitU orbitV hJoint
    (selected b).ball.index (selected b).ball.inside wL hτ0 hτT

theorem pieceCoefficient_le_weight {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) {t : ℝ} (ht : t∈Icc 0 τ) :
    pieceCoefficient G c u v hT cap hcap orbitU orbitV a b t≤
      pieceBound G c u v hT cap hcap orbitU orbitV a hJoint b hne hτ0 hτT*
        weight G c u v hT cap hcap orbitU orbitV a t := by
  let Λv : ℝ→ℝ := GeometricWeightedCurvatureOverlapTime.curvatureCoefficient G c o
    (selected b).ball.inside hwL flow (GeometricPointDataWeightedEnergy.outputs G c u v hT cap (selected b)) OF (selected b).ball.positive
  have hb := GeometricWeightedCriticalProduct.weighted_energy_le_bound G c u v hT orbitU orbitV hJoint
    (selected b).ball.index (selected b).ball.inside (selected b).pair.right
    (GeometricPointDataWeightedEnergy.positive G c u v hT cap (selected b) orbitU orbitV)
    (selected b).ball.positive wL (GeometricCurvatureOverlapEnergy.leftSmooth G c o) hwL hτ0 hτT ht
  change t*Λv t≤_ at hb
  have hC : 0≤64*iw*Cs := mul_nonneg
    (mul_nonneg (by norm_num) (GeometricNativeCurvatureCoveredEnergy.inverseWeight_nonneg G c u v hT cap hcap orbitU orbitV (selected a) b hne))
    (GeometricSelectedOverlapGeneratorSource.constant_nonneg G c u v hT cap hcap orbitU orbitV a b hne)
  have hm := mul_le_mul_of_nonneg_left hb
    (mul_nonneg (weight_nonneg G c u v hT cap hcap orbitU orbitV a t) hC)
  exact (by
    unfold pieceCoefficient GeometricSelectedNativeCausalValue.pieceCoefficient
    rw [dite_eq_left hne]
    change weight G c u v hT cap hcap orbitU orbitV a t*(64*iw*Cs*(t*Λv t))≤_
    calc
      _=(weight G c u v hT cap hcap orbitU orbitV a t*(64*iw*Cs))*(t*Λv t) := by ring
      _≤_ := hm
      _=_ := by unfold pieceBound;ring)
end Pair

include hJoint in
theorem pieceCoefficient_integrable (b : J) {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (pieceCoefficient G c u v hT cap hcap orbitU orbitV a b) (Icc 0 τ) volume := by
  have hs : Icc (0 : ℝ) τ⊆Icc 0 T := Icc_subset_Icc_right hτT.le
  have hW := (weight_integrable G c u v hT cap hcap orbitU orbitV a).mono_set hs
  have hP := (GeometricSelectedNativeCausalValue.pieceCoefficient_integrable G c u v hT cap hcap orbitU orbitV a b).mono_set hs
  have hm := hW.aestronglyMeasurable.mul hP.aestronglyMeasurable
  by_cases h : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV (selected a) b).Nonempty
  · apply (hW.const_mul (pieceBound G c u v hT cap hcap orbitU orbitV a hJoint b h hτ0 hτT)).mono' hm
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    change ‖pieceCoefficient G c u v hT cap hcap orbitU orbitV a b t‖≤_
    rw [Real.norm_of_nonneg (pieceCoefficient_nonneg G c u v hT cap hcap orbitU orbitV a b ht.1)]
    exact pieceCoefficient_le_weight G c u v hT cap hcap orbitU orbitV a hJoint b h hτ0 hτT ht
  · have he : pieceCoefficient G c u v hT cap hcap orbitU orbitV a b=(fun _ : ℝ=>0) := by
      funext t
      simp only [pieceCoefficient,GeometricSelectedNativeCausalValue.pieceCoefficient,dite_eq_right h,mul_zero]
    rw [he]
    exact integrable_zero _ _ _

include hJoint in
theorem coefficient_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (coefficient G c u v hT cap hcap orbitU orbitV a) (Icc 0 τ) volume := by
  have he : coefficient G c u v hT cap hcap orbitU orbitV a=
      fun t=>∑ b : J,pieceCoefficient G c u v hT cap hcap orbitU orbitV a b t :=
    funext (coefficient_eq_sum G c u v hT cap hcap orbitU orbitV a)
  rw [he]
  exact integrable_finsetSum Finset.univ (fun b _=>
    pieceCoefficient_integrable G c u v hT cap hcap orbitU orbitV a hJoint b hτ0 hτT)

include hJoint in
theorem causalProduct_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) :
    IntegrableOn (fun t=>coefficient G c u v hT cap hcap orbitU orbitV a t*H t) (Icc 0 τ) volume :=
  (coefficient_integrable G c u v hT cap hcap orbitU orbitV a hJoint hτ0 hτT).mul_continuousOn
    ((GeometricSelectedDerivativeEndpointCausal.history_continuousOn G c u v hT cap hcap orbitU orbitV).mono
      (Icc_subset_Icc_right hτT.le)) isCompact_Icc

def energyWeight (t : ℝ) : ℝ :=
  GeometricNativeCurvatureCoveredEnergy.constant G c u v hT cap hcap orbitU orbitV (selected a)*
    weight G c u v hT cap hcap orbitU orbitV a t

theorem energyWeight_nonneg (t : ℝ) : 0≤energyWeight G c u v hT cap hcap orbitU orbitV a t :=
  mul_nonneg (GeometricNativeCurvatureCoveredEnergy.constant_nonneg G c u v hT cap hcap orbitU orbitV (selected a))
    (weight_nonneg G c u v hT cap hcap orbitU orbitV a t)

theorem energyWeight_integrable : IntegrableOn
    (energyWeight G c u v hT cap hcap orbitU orbitV a) (Icc 0 T) volume :=
  (weight_integrable G c u v hT cap hcap orbitU orbitV a).const_mul _

theorem weightedNative_integrable : IntegrableOn
    (fun t=>weight G c u v hT cap hcap orbitU orbitV a t*
      GeometricNativeCurvatureCoveredTime.nativeEnergy G c u v hT cap (selected a) t) (Icc 0 T) volume :=
  (weight_integrable G c u v hT cap hcap orbitU orbitV a).mul_continuousOn
    (GeometricNativeCurvatureCoveredTime.nativeEnergy_continuous G c u v hT cap (selected a)).continuousOn isCompact_Icc

theorem selectedProduct_integrable : IntegrableOn
    (fun t=>energyWeight G c u v hT cap hcap orbitU orbitV a t*
      GeometricFiniteHodgeEnergy.selectedEnergy G c u v hT cap orbitU orbitV hcap t) (Icc 0 T) volume :=
  (energyWeight_integrable G c u v hT cap hcap orbitU orbitV a).mul_continuousOn
    (GeometricFiniteHodgeEnergy.energy_continuous G c u v hT cap (Subtype.val : J→M) selected).continuousOn isCompact_Icc

include hJoint in
theorem weightedError_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) : IntegrableOn
    (fun t=>weight G c u v hT cap hcap orbitU orbitV a t*
      GeometricNativeCurvatureCoveredEnergy.error G c u v hT cap hcap orbitU orbitV (selected a) t) (Icc 0 τ) volume := by
  have hs : Icc (0 : ℝ) τ⊆Icc 0 T := Icc_subset_Icc_right hτT.le
  have hW := (weight_integrable G c u v hT cap hcap orbitU orbitV a).mono_set hs
  have hE := GeometricNativeCurvatureCoveredEnergy.error_integrable G c u v hT cap hcap orbitU orbitV
    (selected a) ⟨hτ0.le,hτT.le⟩ ⟨hτ0.le,le_rfl⟩
  apply (causalProduct_integrable G c u v hT cap hcap orbitU orbitV a hJoint hτ0 hτT).mono'
    (hW.aestronglyMeasurable.mul hE.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change ‖weight G c u v hT cap hcap orbitU orbitV a t*
    GeometricNativeCurvatureCoveredEnergy.error G c u v hT cap hcap orbitU orbitV (selected a) t‖≤_
  rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg G c u v hT cap hcap orbitU orbitV a t)
    (GeometricNativeCurvatureCoveredEnergy.error_nonneg G c u v hT cap hcap orbitU orbitV (selected a) t))]
  exact weightedError_le_causal G c u v hT cap hcap orbitU orbitV a ⟨ht.1,ht.2.trans hτT.le⟩

include hJoint in
theorem weightedError_integral_le_causal {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    (∫ s in Icc 0 t,weight G c u v hT cap hcap orbitU orbitV a s*
      GeometricNativeCurvatureCoveredEnergy.error G c u v hT cap hcap orbitU orbitV (selected a) s)≤
        ∫ s in Icc 0 t,coefficient G c u v hT cap hcap orbitU orbitV a s*H s :=
  integral_mono_ae
    ((weightedError_integrable G c u v hT cap hcap orbitU orbitV a hJoint hτ0 hτT).mono_set (Icc_subset_Icc_right ht.2))
    ((causalProduct_integrable G c u v hT cap hcap orbitU orbitV a hJoint hτ0 hτT).mono_set (Icc_subset_Icc_right ht.2))
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs=>
      weightedError_le_causal G c u v hT cap hcap orbitU orbitV a (t := s) ⟨hs.1,hs.2.trans (ht.2.trans hτT.le)⟩)

include hJoint in
theorem weightedNative_integral_le_causal {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    (∫ s in Icc 0 t,weight G c u v hT cap hcap orbitU orbitV a s*
      GeometricNativeCurvatureCoveredTime.nativeEnergy G c u v hT cap (selected a) s)≤
        (∫ s in Icc 0 t,energyWeight G c u v hT cap hcap orbitU orbitV a s*
          GeometricFiniteHodgeEnergy.selectedEnergy G c u v hT cap orbitU orbitV hcap s)+
        ∫ s in Icc 0 t,coefficient G c u v hT cap hcap orbitU orbitV a s*H s := by
  have hs : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc_right (ht.2.trans hτT.le)
  have hE := (selectedProduct_integrable G c u v hT cap hcap orbitU orbitV a).mono_set hs
  have hH := (causalProduct_integrable G c u v hT cap hcap orbitU orbitV a hJoint hτ0 hτT).mono_set (Icc_subset_Icc_right ht.2)
  have hm := integral_mono_ae
    ((weightedNative_integrable G c u v hT cap hcap orbitU orbitV a).mono_set hs) (hE.add hH)
    ((ae_restrict_mem measurableSet_Icc).mono fun s hst=>
      (weighted_nativeEnergy_le_causal G c u v hT cap hcap orbitU orbitV a ⟨hst.1,hst.2.trans (ht.2.trans hτT.le)⟩).trans_eq
        (by
          change _=energyWeight G c u v hT cap hcap orbitU orbitV a s*
            GeometricFiniteHodgeEnergy.selectedEnergy G c u v hT cap orbitU orbitV hcap s+
            coefficient G c u v hT cap hcap orbitU orbitV a s*H s
          dsimp only [energyWeight]
          ring))
  exact hm.trans_eq (integral_add hE hH)

end
end YangMillsUniqueness.Geometry.GeometricFirstEnergyCausalFeedback
