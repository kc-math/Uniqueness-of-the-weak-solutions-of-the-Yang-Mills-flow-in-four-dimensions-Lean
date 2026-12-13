import YangMillsUniqueness.Geometry.GeometricFirstEnergyCausalFeedback

/-! The actual FIRST coupled energy inequality on the literal selected
family. Every first-energy remainder is retained and its two genuine
energy/history coefficients have derived time integrability. -/
namespace YangMillsUniqueness.Geometry.GeometricFirstCausalEnergyInequality
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

private theorem sum_integral_products {A : Type*} [Fintype A] (μ : Measure ℝ)
    (f : A→ℝ→ℝ) (g : ℝ→ℝ) (hi : ∀ a,Integrable (fun t=>f a t*g t) μ) :
    (∑ a : A,∫ t,f a t*g t ∂μ)=∫ t,(∑ a : A,f a t)*g t ∂μ := by
  simp_rw [Finset.sum_mul]
  exact (integral_finsetSum Finset.univ (fun a _=>hi a)).symm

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
local notation "pt" => (Subtype.val : J→M)
local notation "H" => GeometricSelectedDerivativeEndpointCausal.history G c u v hT cap hcap orbitU orbitV
local notation "E" => GeometricFiniteHodgeEnergy.selectedEnergy G c u v hT cap orbitU orbitV hcap
local notation "hp" => GeometricFiniteHodgeEnergy.positiveRight G c u v hT cap pt selected orbitU orbitV
local notation "d₁" => GeometricFiniteHodgeEnergy.physicalDatum G c u v hT cap pt selected
local notation "El" => GeometricFiniteHodgeEnergy.localEnergy G c u v hT cap pt selected
local notation "LE" => GeometricFiniteHodgeEnergy.localError G c u v hT cap pt selected orbitU orbitV
variable (ε : ℝ) (a : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)

def generatorCoefficient (t : ℝ) : ℝ := GeometricMetricGeneratorEstimate.coefficient G c (selected a).ball.index
  (selected a).ball.inside u v (selected a).pair.left (selected a).pair.right (d₁ a) (hp a) (selected a).ball.positive t
local notation "K" => generatorCoefficient G c u v hT cap hcap orbitU orbitV

def fifthScale : ℝ := GeometricMetricGeneratorEstimate.comparisonConstant G c (selected a).ball.index
  (selected a).ball.inside u v (selected a).pair.left (selected a).pair.right (d₁ a)/
    GeometricFiniteHodgeEnergy.leadingParameter G c ε

def fifthWeight (t : ℝ) : ℝ := fifthScale G c u v hT cap hcap orbitU orbitV ε a*K a t

def localEnergyWeight (t : ℝ) : ℝ :=
  GeometricFirstEnergyCausalFeedback.energyWeight G c u v hT cap hcap orbitU orbitV a t+
    fifthWeight G c u v hT cap hcap orbitU orbitV ε a t

theorem fifthScale_nonneg (hε : 0<ε) : 0≤fifthScale G c u v hT cap hcap orbitU orbitV ε a :=
  div_nonneg (GeometricMetricGeneratorEstimate.comparisonConstant_nonneg G c (selected a).ball.index
    (selected a).ball.inside u v (selected a).pair.left (selected a).pair.right (d₁ a))
    (GeometricFiniteHodgeEnergy.leadingParameter_pos G c hε).le

theorem fifthWeight_nonneg (hε : 0<ε) (t : ℝ) : 0≤fifthWeight G c u v hT cap hcap orbitU orbitV ε a t :=
  mul_nonneg (fifthScale_nonneg G c u v hT cap hcap orbitU orbitV ε a hε)
    (GeometricMetricGeneratorEstimate.coefficient_nonneg G c (selected a).ball.index
      (selected a).ball.inside u v (selected a).pair.left (selected a).pair.right (d₁ a) (hp a) (selected a).ball.positive t)

theorem fifthWeight_integrable : IntegrableOn
    (fifthWeight G c u v hT cap hcap orbitU orbitV ε a) (Icc 0 T) volume :=
  (GeometricMetricGeneratorEstimate.coefficient_integrable G c (selected a).ball.index
    (selected a).ball.inside u v (selected a).pair.left (selected a).pair.right (d₁ a) (hp a) (selected a).ball.positive).const_mul _

theorem localEnergyWeight_nonneg (hε : 0<ε) (t : ℝ) :
    0≤localEnergyWeight G c u v hT cap hcap orbitU orbitV ε a t :=
  add_nonneg (GeometricFirstEnergyCausalFeedback.energyWeight_nonneg G c u v hT cap hcap orbitU orbitV a t)
    (fifthWeight_nonneg G c u v hT cap hcap orbitU orbitV ε a hε t)

theorem localEnergyWeight_integrable : IntegrableOn
    (localEnergyWeight G c u v hT cap hcap orbitU orbitV ε a) (Icc 0 T) volume :=
  (GeometricFirstEnergyCausalFeedback.energyWeight_integrable G c u v hT cap hcap orbitU orbitV a).add
    (fifthWeight_integrable G c u v hT cap hcap orbitU orbitV ε a)

theorem localEnergy_le_selected (t : ℝ) : El a t≤E t :=
  Finset.single_le_sum (fun b _=>GeometricFiniteHodgeEnergy.localEnergy_nonneg G c u v hT cap pt selected b t)
    (Finset.mem_univ a)

theorem fifth_selected_product_integrable : IntegrableOn
    (fun t=>fifthWeight G c u v hT cap hcap orbitU orbitV ε a t*E t) (Icc 0 T) volume :=
  (fifthWeight_integrable G c u v hT cap hcap orbitU orbitV ε a).mul_continuousOn
    (GeometricFiniteHodgeEnergy.energy_continuous G c u v hT cap pt selected).continuousOn isCompact_Icc

theorem localProduct_integrable : IntegrableOn
    (fun t=>localEnergyWeight G c u v hT cap hcap orbitU orbitV ε a t*E t) (Icc 0 T) volume :=
  (localEnergyWeight_integrable G c u v hT cap hcap orbitU orbitV ε a).mul_continuousOn
    (GeometricFiniteHodgeEnergy.energy_continuous G c u v hT cap pt selected).continuousOn isCompact_Icc

theorem fifth_integral_le (hε : 0<ε) {t : ℝ} (ht : t∈Icc 0 T) :
    fifthScale G c u v hT cap hcap orbitU orbitV ε a*(∫ s in Icc 0 t,K a s*El a s)≤
      ∫ s in Icc 0 t,fifthWeight G c u v hT cap hcap orbitU orbitV ε a s*E s := by
  have hs : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc_right ht.2
  have hK := GeometricMetricGeneratorEstimate.coefficient_integrable G c (selected a).ball.index
    (selected a).ball.inside u v (selected a).pair.left (selected a).pair.right (d₁ a) (hp a) (selected a).ball.positive
  have hl := (hK.mul_continuousOn (GeometricFiniteHodgeEnergy.localEnergy_continuous G c u v hT cap pt selected a).continuousOn isCompact_Icc).mono_set hs
  have hg := (hK.mul_continuousOn (GeometricFiniteHodgeEnergy.energy_continuous G c u v hT cap pt selected).continuousOn isCompact_Icc).mono_set hs
  have hm := integral_mono_ae hl hg (Eventually.of_forall (fun s=>
    mul_le_mul_of_nonneg_left (localEnergy_le_selected G c u v hT cap hcap orbitU orbitV a s)
      (GeometricMetricGeneratorEstimate.coefficient_nonneg G c (selected a).ball.index
        (selected a).ball.inside u v (selected a).pair.left (selected a).pair.right (d₁ a) (hp a) (selected a).ball.positive s)))
  calc
    _≤fifthScale G c u v hT cap hcap orbitU orbitV ε a*(∫ s in Icc 0 t,K a s*E s) :=
      mul_le_mul_of_nonneg_left hm (fifthScale_nonneg G c u v hT cap hcap orbitU orbitV ε a hε)
    _=(∫ s in Icc 0 t,fifthScale G c u v hT cap hcap orbitU orbitV ε a*(K a s*E s)) := (integral_const_mul _ _).symm
    _=_ := integral_congr_ae (Eventually.of_forall (fun s=>by dsimp only [fifthWeight];ring))

variable (hJoint : UniformParentJointSourceRealization.Joint G c u v orbitU orbitV)

include hJoint in
theorem localError_le_causal (hε : 0<ε) {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    LE ε a t≤(∫ s in Icc 0 t,localEnergyWeight G c u v hT cap hcap orbitU orbitV ε a s*E s)+
      ∫ s in Icc 0 t,GeometricFirstEnergyCausalFeedback.coefficient G c u v hT cap hcap orbitU orbitV a s*H s := by
  have htT : t∈Icc 0 T := ⟨ht.1,ht.2.trans hτT.le⟩
  have h0 := GeometricFirstEnergyNativeRemainders.localError_le G c u v cap pt selected orbitU orbitV ε a htT
  have h1 := GeometricFirstEnergyCausalFeedback.weightedNative_integral_le_causal G c u v hT cap hcap orbitU orbitV a hJoint hτ0 hτT ht
  have h2 := fifth_integral_le G c u v hT cap hcap orbitU orbitV ε a hε htT
  have hs : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc_right htT.2
  have hE := (GeometricFirstEnergyCausalFeedback.selectedProduct_integrable G c u v hT cap hcap orbitU orbitV a).mono_set hs
  have hF := (fifth_selected_product_integrable G c u v hT cap hcap orbitU orbitV ε a).mono_set hs
  have he : (∫ s in Icc 0 t,localEnergyWeight G c u v hT cap hcap orbitU orbitV ε a s*E s)=
      (∫ s in Icc 0 t,GeometricFirstEnergyCausalFeedback.energyWeight G c u v hT cap hcap orbitU orbitV a s*E s)+
      ∫ s in Icc 0 t,fifthWeight G c u v hT cap hcap orbitU orbitV ε a s*E s := by
    calc
      _=(∫ s in Icc 0 t,
        GeometricFirstEnergyCausalFeedback.energyWeight G c u v hT cap hcap orbitU orbitV a s*E s+
          fifthWeight G c u v hT cap hcap orbitU orbitV ε a s*E s) :=
        integral_congr_ae (Eventually.of_forall (fun s=>by dsimp only [localEnergyWeight];ring))
      _=_ := integral_add hE hF
  change LE ε a t≤_ at h0
  change (∫ s in Icc 0 t,GeometricFirstEnergyCausalFeedback.weight G c u v hT cap hcap orbitU orbitV a s*
    GeometricNativeCurvatureCoveredTime.nativeEnergy G c u v hT cap (selected a) s)≤_ at h1
  change LE ε a t≤(∫ s in Icc 0 t,GeometricFirstEnergyCausalFeedback.weight G c u v hT cap hcap orbitU orbitV a s*
    GeometricNativeCurvatureCoveredTime.nativeEnergy G c u v hT cap (selected a) s)+
    fifthScale G c u v hT cap hcap orbitU orbitV ε a*(∫ s in Icc 0 t,K a s*El a s) at h0
  linarith only [h0,h1,h2,he]

def energyCoefficient (t : ℝ) : ℝ := ∑ a : J,localEnergyWeight G c u v hT cap hcap orbitU orbitV ε a t

def historyCoefficient (t : ℝ) : ℝ := ∑ a : J,
  GeometricFirstEnergyCausalFeedback.coefficient G c u v hT cap hcap orbitU orbitV a t

theorem energyCoefficient_nonneg (hε : 0<ε) (t : ℝ) : 0≤energyCoefficient G c u v hT cap hcap orbitU orbitV ε t :=
  Finset.sum_nonneg (fun a _=>localEnergyWeight_nonneg G c u v hT cap hcap orbitU orbitV ε a hε t)

theorem energyCoefficient_integrable : IntegrableOn
    (energyCoefficient G c u v hT cap hcap orbitU orbitV ε) (Icc 0 T) volume :=
  integrable_finsetSum Finset.univ (fun a _=>localEnergyWeight_integrable G c u v hT cap hcap orbitU orbitV ε a)

theorem historyCoefficient_nonneg {t : ℝ} (ht : 0≤t) : 0≤historyCoefficient G c u v hT cap hcap orbitU orbitV t :=
  Finset.sum_nonneg (fun a _=>GeometricFirstEnergyCausalFeedback.coefficient_nonneg G c u v hT cap hcap orbitU orbitV a ht)

include hJoint in
theorem historyCoefficient_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) : IntegrableOn
    (historyCoefficient G c u v hT cap hcap orbitU orbitV) (Icc 0 τ) volume :=
  integrable_finsetSum Finset.univ (fun a _=>
    GeometricFirstEnergyCausalFeedback.coefficient_integrable G c u v hT cap hcap orbitU orbitV a hJoint hτ0 hτT)

include hJoint in
theorem selectedError_le_causal (hε : 0<ε) {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    GeometricFiniteHodgeEnergy.selectedError G c u v hT cap orbitU orbitV hcap ε t≤
      (∫ s in Icc 0 t,energyCoefficient G c u v hT cap hcap orbitU orbitV ε s*E s)+
        ∫ s in Icc 0 t,historyCoefficient G c u v hT cap hcap orbitU orbitV s*H s := by
  have hs : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc_right (ht.2.trans hτT.le)
  have hsum := Finset.sum_le_sum (fun a (_ : a∈(Finset.univ : Finset J))=>
    localError_le_causal G c u v hT cap hcap orbitU orbitV ε a hJoint hε hτ0 hτT ht)
  have he := sum_integral_products (volume.restrict (Icc 0 t))
    (fun a s=>localEnergyWeight G c u v hT cap hcap orbitU orbitV ε a s) E
    (fun a=>(localProduct_integrable G c u v hT cap hcap orbitU orbitV ε a).mono_set hs)
  have hh := sum_integral_products (volume.restrict (Icc 0 t))
    (fun a s=>GeometricFirstEnergyCausalFeedback.coefficient G c u v hT cap hcap orbitU orbitV a s) H
    (fun a=>(GeometricFirstEnergyCausalFeedback.causalProduct_integrable G c u v hT cap hcap orbitU orbitV a hJoint hτ0 hτT).mono_set (Icc_subset_Icc_right ht.2))
  rw [Finset.sum_add_distrib,he,hh] at hsum
  exact hsum

include hJoint in
theorem first_coupled_inequality (hε : 0<ε) {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    E t+(∫ s in Icc 0 t,GeometricFiniteHodgeEnergy.selectedDissipation G c u v hT cap orbitU orbitV hcap s)≤
      GeometricFiniteHodgeEnergy.leadingParameter G c ε*H t+
        (∫ s in Icc 0 t,energyCoefficient G c u v hT cap hcap orbitU orbitV ε s*E s)+
        ∫ s in Icc 0 t,historyCoefficient G c u v hT cap hcap orbitU orbitV s*H s :=
  (GeometricFiniteHodgeEnergy.selected_energy_le G c u v hT cap orbitU orbitV hcap hε
    ⟨ht.1,ht.2.trans hτT.le⟩).trans
      ((add_le_add_right (selectedError_le_causal G c u v hT cap hcap orbitU orbitV ε hJoint hε hτ0 hτT ht) _).trans_eq
        (by dsimp only [GeometricSelectedDerivativeEndpointCausal.history];ring))

end
end YangMillsUniqueness.Geometry.GeometricFirstCausalEnergyInequality
