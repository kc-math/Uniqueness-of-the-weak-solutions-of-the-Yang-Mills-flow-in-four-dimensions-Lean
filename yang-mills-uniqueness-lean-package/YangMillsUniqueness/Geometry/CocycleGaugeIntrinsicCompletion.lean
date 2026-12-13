import YangMillsUniqueness.Geometry.CocycleGaugeZeroFormEnergy
import YangMillsUniqueness.Geometry.CocycleGaugeReferenceMultiplier
import YangMillsUniqueness.Analysis.CauchyComparison
import YangMillsUniqueness.Analysis.ClosedTargetLimit

/-! Intrinsic Cauchy control of actual proper gauge zero-forms produces
genuine canonical native limits. A target gauge is not supplied. The
representation of an original principal H1 norm remains separate. -/
namespace YangMillsUniqueness.Geometry.CocycleGaugeIntrinsicCompletion
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter Metric
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "J" => Index G c
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := AmbientFiber)
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "datum" => CocycleCanonicalFrames.frameData G c
local notation "μ" => RiemannianVolume.volume (M := M)
local notation "orthogonal" => CompactPrincipalReference.orthogonal_changes G datum
local notation "localGauge" => CocycleProperH1Gauge.localGauge G c
local notation "covariant" => CocycleGaugeReferenceDerivative.intrinsic G c

def pairEnergy (S R : CocycleProperH1Gauge.Space G c) : ℝ :=
  CocycleGaugeZeroFormEnergy.energy G c S R+‖covariant S-covariant R‖^2

def IntrinsicCauchy (S : ℕ→CocycleProperH1Gauge.Space G c) : Prop :=
  ∀ ε : ℝ,0<ε→∃ N : ℕ,∀ m≥N,∀ n≥N,pairEnergy G c (S m) (S n)<ε

omit [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)] in
theorem zero_energy_nonneg (S R : CocycleProperH1Gauge.Space G c) :
    0≤CocycleGaugeZeroFormEnergy.energy G c S R :=
  integral_nonneg (CocycleGaugeZeroFormEnergy.density_nonneg G c S R)

theorem native_values_cauchy (S : ℕ→CocycleProperH1Gauge.Space G c)
    (hS : IntrinsicCauchy G c S) (i : J) :
    CauchySeq (fun n=>(localGauge (S n) i).value.val) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := hS ((patches i).densityLower*ε^2)
    (mul_pos (patches i).densityLower_pos (sq_pos_of_pos hε))
  refine ⟨N,fun m hm n hn=>?_⟩
  rw [dist_eq_norm]
  have hv := CocycleGaugeZeroFormEnergy.native_norm_sq_le G c (S m) (S n) i
  have hv' : (patches i).densityLower*
      ‖(localGauge (S m) i).value.val-(localGauge (S n) i).value.val‖^2≤
      CocycleGaugeZeroFormEnergy.energy G c (S m) (S n) :=
    (le_inv_mul_iff₀ (patches i).densityLower_pos).mp hv
  have he : CocycleGaugeZeroFormEnergy.energy G c (S m) (S n)≤pairEnergy G c (S m) (S n) :=
    le_add_of_nonneg_right (sq_nonneg _)
  have hsq := (mul_lt_mul_iff_right₀ (patches i).densityLower_pos).mp
    (hv'.trans_lt (he.trans_lt (hN m hm n hn)))
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq

theorem intrinsic_derivatives_cauchy (S : ℕ→CocycleProperH1Gauge.Space G c)
    (hS : IntrinsicCauchy G c S) : CauchySeq (fun n=>covariant (S n)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := hS (ε^2) (sq_pos_of_pos hε)
  refine ⟨N,fun m hm n hn=>?_⟩
  rw [dist_eq_norm]
  have he : ‖covariant (S m)-covariant (S n)‖^2≤pairEnergy G c (S m) (S n) :=
    le_add_of_nonneg_left (zero_energy_nonneg G c (S m) (S n))
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (he.trans_lt (hN m hm n hn))

theorem native_gradients_cauchy (S : ℕ→CocycleProperH1Gauge.Space G c)
    (hS : IntrinsicCauchy G c S) (i : J) :
    CauchySeq (fun n=>(localGauge (S n) i).derivative) := by
  let a : ℝ := (Real.sqrt (CompactBundleIntrinsicL2Space.data orthogonal).lower)⁻¹
  let b : ℝ := CocycleGaugeReferenceMultiplier.bound G c i
  have ha : 0≤a := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hb : 0≤b := CocycleGaugeReferenceMultiplier.bound_nonneg G c i
  apply CauchyComparison.of_dist_le_mul (add_nonneg ha hb)
    (v := fun n=>(covariant (S n),(localGauge (S n) i).value.val)) _
    ((intrinsic_derivatives_cauchy G c S hS).prodMk (native_values_cauchy G c S hS i))
  intro n m
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm,dist_eq_norm]
  have h := CocycleGaugeReferenceMultiplier.norm_derivative_difference_le_intrinsic G c (S n) (S m) i
  change _≤a*‖covariant (S n)-covariant (S m)‖+
    b*‖(localGauge (S n) i).value.val-(localGauge (S m) i).value.val‖ at h
  refine h.trans ?_
  calc
    _≤a*max ‖covariant (S n)-covariant (S m)‖
          ‖(localGauge (S n) i).value.val-(localGauge (S m) i).value.val‖+
        b*max ‖covariant (S n)-covariant (S m)‖
          ‖(localGauge (S n) i).value.val-(localGauge (S m) i).value.val‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _=_ := by ring

theorem local_limits (S : ℕ→CocycleProperH1Gauge.Space G c) (hS : IntrinsicCauchy G c S) :
    ∃ Q : ∀ i : J,CocycleProperH1Gauge.Native G c i,∀ i : J,
      Tendsto (fun n=>(localGauge (S n) i).value.val) atTop (𝓝 (Q i).value.val) ∧
      Tendsto (fun n=>(localGauge (S n) i).derivative) atTop (𝓝 (Q i).derivative) := by
  choose q hq using fun i : J=>cauchySeq_tendsto_of_complete (native_values_cauchy G c S hS i)
  choose D hD using fun i : J=>cauchySeq_tendsto_of_complete (native_gradients_cauchy G c S hS i)
  have hg (i : J) : ∀ᵐ y ∂domainMeasure (patches i).U,q i y∈G.carrier :=
    ClosedTargetLimit.ae_mem_of_tendsto G.closed (fun n=>(localGauge (S n) i).value.property) (hq i)
  have hw (i : J) : WeakGradient (patches i).U (q i) (D i) :=
    WeakSobolevClosed.weakGradient_of_L2_tendsto (patches i).U
      (fun n=>(localGauge (S n) i).value.val) (fun n=>(localGauge (S n) i).derivative)
      (fun n=>(localGauge (S n) i).weak_gradient) (hq i) (hD i)
  exact ⟨fun i=>⟨⟨q i,hg i⟩,D i,hw i⟩,fun i=>⟨hq i,hD i⟩⟩

omit [T2Space M] in
private theorem base_ae_of_native (i : J) {P : Domain→Prop}
    (hP : ∀ᵐ y ∂domainMeasure (patches i).U,P y) :
    ∀ᵐ x ∂(μ).restrict (patches i).region,P (chartAt Domain (centers i) x) := by
  filter_upwards [(RiemannianPatchAE.forward_quasi (patches i)).ae hP,
    ae_restrict_mem (patches i).region_open.measurableSet] with x hx hu
  rwa [RiemannianPatchAE.forward_eq (centers i) ((patches i).region_source hu)] at hx

omit [T2Space M] in
/-- Actual principal value coherence passes to native L2 limits. The
two AE subsequences and their countable null sets are constructed here. -/
theorem limits_compatible (S : ℕ→CocycleProperH1Gauge.Space G c)
    (Q : ∀ i : J,CocycleProperH1Gauge.Native G c i)
    (hQ : ∀ i : J,Tendsto (fun n=>(localGauge (S n) i).value.val) atTop (𝓝 (Q i).value.val)) :
    CocycleProperH1Gauge.Compatible G c Q := by
  intro i j
  obtain ⟨ns,hns,hni⟩ := (tendstoInMeasure_of_tendsto_Lp (hQ i)).exists_seq_tendsto_ae
  have hj := (hQ j).comp hns.tendsto_atTop
  obtain ⟨ms,hms,hnj⟩ := (tendstoInMeasure_of_tendsto_Lp hj).exists_seq_tendsto_ae
  have hi := base_ae_of_native G c i (hni.mono fun _ hx=>hx.comp hms.tendsto_atTop)
  have hj' := base_ae_of_native G c j hnj
  have hi' := ae_restrict_of_ae_restrict_of_subset
    (show (patches i).region∩(patches j).region⊆(patches i).region from inter_subset_left) hi
  have hj'' := ae_restrict_of_ae_restrict_of_subset
    (show (patches i).region∩(patches j).region⊆(patches j).region from inter_subset_right) hj'
  have he : ∀ᵐ x ∂(μ).restrict ((patches i).region∩(patches j).region),∀ n : ℕ,
      (localGauge (S (ns (ms n))) i).value.val (chartAt Domain (centers i) x)=
        (datum).transition j i x*(localGauge (S (ns (ms n))) j).value.val (chartAt Domain (centers j) x)*
          MatrixFiber.transpose ((datum).transition j i x) :=
    ae_all_iff.mpr fun n=>CocycleProperH1Gauge.localGauge_compatible G c (S (ns (ms n))) i j
  filter_upwards [hi',hj'',he] with x hL hR heq
  have hK := (tendsto_const_nhds (x := (datum).transition j i x)).mul hR
  have hRight := hK.mul_const (MatrixFiber.transpose ((datum).transition j i x))
  exact tendsto_nhds_unique (hL.congr' (Eventually.of_forall heq)) hRight

/-- Intrinsic Cauchy control produces ONE actual global proper H1
gauge, with both canonical value and ordinary weak-gradient limits. -/
theorem exists_global_limit (S : ℕ→CocycleProperH1Gauge.Space G c) (hS : IntrinsicCauchy G c S) :
    ∃ R : CocycleProperH1Gauge.Space G c,∀ i : J,
      Tendsto (fun n=>(localGauge (S n) i).value.val) atTop (𝓝 (localGauge R i).value.val) ∧
      Tendsto (fun n=>(localGauge (S n) i).derivative) atTop (𝓝 (localGauge R i).derivative) := by
  obtain ⟨Q,hQ⟩ := local_limits G c S hS
  let A : CocycleProperH1Gauge.Atlas G c := ⟨Q,limits_compatible G c S Q (fun i=>(hQ i).1)⟩
  refine ⟨CocycleProperH1Gauge.ofAtlas G c A,?_⟩
  intro i
  rw [CocycleProperH1Gauge.localGauge_ofAtlas]
  exact hQ i

omit [T2Space M] in
theorem global_limit_unique (S : ℕ→CocycleProperH1Gauge.Space G c)
    (R T : CocycleProperH1Gauge.Space G c)
    (hR : ∀ i : J,Tendsto (fun n=>(localGauge (S n) i).value.val) atTop (𝓝 (localGauge R i).value.val))
    (hT : ∀ i : J,Tendsto (fun n=>(localGauge (S n) i).value.val) atTop (𝓝 (localGauge T i).value.val)) : R=T := by
  apply (CocycleProperH1Gauge.equivalence G c).injective
  apply Subtype.ext
  funext i
  exact CocycleProperH1Gauge.onDomain_ext (patches i).open_patch _ _ (tendsto_nhds_unique (hR i) (hT i))

theorem covariant_tendsto (S : ℕ→CocycleProperH1Gauge.Space G c) (hS : IntrinsicCauchy G c S)
    (R : CocycleProperH1Gauge.Space G c)
    (hR : ∀ i : J,
      Tendsto (fun n=>(localGauge (S n) i).value.val) atTop (𝓝 (localGauge R i).value.val) ∧
      Tendsto (fun n=>(localGauge (S n) i).derivative) atTop (𝓝 (localGauge R i).derivative)) :
    Tendsto (fun n=>covariant (S n)) atTop (𝓝 (covariant R)) := by
  obtain ⟨C,hC⟩ := cauchySeq_tendsto_of_complete (intrinsic_derivatives_cauchy G c S hS)
  have hlocal (i : J) : CompactBundleIntrinsicL2Space.localValue orthogonal i C=
      CocycleGaugeReferenceDerivative.native G c R i := by
    have hL := ((CompactBundleIntrinsicL2Space.localValue orthogonal i).continuous.tendsto C).comp hC
    have hNative : Tendsto (fun n=>CocycleGaugeReferenceDerivative.native G c (S n) i) atTop
        (𝓝 (CocycleGaugeReferenceDerivative.native G c R i)) := by
      simpa only [Function.comp_apply,←CocycleGaugeReferenceMultiplier.native_eq] using
        (hR i).2.add (((CocycleGaugeReferenceMultiplier.operator G c i).continuous.tendsto
          (localGauge R i).value.val).comp (hR i).1)
    have hL' : Tendsto (fun n=>CocycleGaugeReferenceDerivative.native G c (S n) i) atTop
        (𝓝 (CompactBundleIntrinsicL2Space.localValue orthogonal i C)) := by
      simpa only [Function.comp_def,CocycleGaugeReferenceMultiplier.intrinsic_localValue] using hL
    exact tendsto_nhds_unique hL' hNative
  have hEq : C=covariant R := by
    apply (CompactBundleIntrinsicL2Space.equivalence orthogonal).symm.injective
    apply Subtype.ext
    apply PiLp.ext
    intro i
    change CompactBundleIntrinsicL2Space.localValue orthogonal i C=
      CompactBundleIntrinsicL2Space.localValue orthogonal i (covariant R)
    rw [hlocal,CocycleGaugeReferenceMultiplier.intrinsic_localValue]
  rwa [hEq] at hC

omit [T2Space M] in
theorem zero_energy_le_sum (S R : CocycleProperH1Gauge.Space G c) :
    CocycleGaugeZeroFormEnergy.energy G c S R≤∑ i : J,(patches i).densityUpper*
      ‖(localGauge S i).value.val-(localGauge R i).value.val‖^2 := by
  have hcover := (FiniteCoverIntegral.bounds μ (fun i : J=>(patches i).region)
    (fun i=>(patches i).region_open.measurableSet) CompactBundleCover.covers
    (CocycleGaugeZeroFormEnergy.density G c S R)
    (fun i=>(CocycleGaugeZeroFormEnergy.patch_integral G c S R i).1)
    (CocycleGaugeZeroFormEnergy.density_nonneg G c S R)).1
  refine hcover.trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [(CocycleGaugeZeroFormEnergy.patch_integral G c S R i).2]
  exact (CocycleGaugeZeroFormEnergy.local_bounds G c S R i).2.2

theorem pairEnergy_tendsto (S : ℕ→CocycleProperH1Gauge.Space G c) (hS : IntrinsicCauchy G c S)
    (R : CocycleProperH1Gauge.Space G c)
    (hR : ∀ i : J,
      Tendsto (fun n=>(localGauge (S n) i).value.val) atTop (𝓝 (localGauge R i).value.val) ∧
      Tendsto (fun n=>(localGauge (S n) i).derivative) atTop (𝓝 (localGauge R i).derivative)) :
    Tendsto (fun n=>pairEnergy G c (S n) R) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n=>∑ i : J,(patches i).densityUpper*
      ‖(localGauge (S n) i).value.val-(localGauge R i).value.val‖^2) atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ (fun i (_ : i∈Finset.univ)=>
      (((hR i).1.sub_const (localGauge R i).value.val).norm.pow 2).const_mul (patches i).densityUpper)
    simpa only [sub_self,norm_zero,zero_pow (by decide : 2≠0),mul_zero,Finset.sum_const_zero] using h
  have he : Tendsto (fun n=>CocycleGaugeZeroFormEnergy.energy G c (S n) R) atTop (𝓝 0) :=
    squeeze_zero (fun n=>zero_energy_nonneg G c (S n) R) (fun n=>zero_energy_le_sum G c (S n) R) hsum
  have hC := ((covariant_tendsto G c S hS R hR).sub_const (covariant R)).norm.pow 2
  simpa only [pairEnergy,sub_self,norm_zero,zero_pow (by decide : 2≠0),add_zero] using he.add hC

/-- Completeness for the literal intrinsic zero-form plus reference-
derivative energy. Its hypotheses do not assume a realized limit gauge. -/
theorem complete (S : ℕ→CocycleProperH1Gauge.Space G c) (hS : IntrinsicCauchy G c S) :
    ∃ R : CocycleProperH1Gauge.Space G c,
      Tendsto (fun n=>pairEnergy G c (S n) R) atTop (𝓝 0) ∧
      ∀ i : J,
        Tendsto (fun n=>(localGauge (S n) i).value.val) atTop (𝓝 (localGauge R i).value.val) ∧
        Tendsto (fun n=>(localGauge (S n) i).derivative) atTop (𝓝 (localGauge R i).derivative) := by
  obtain ⟨R,hR⟩ := exists_global_limit G c S hS
  exact ⟨R,pairEnergy_tendsto G c S hS R hR,hR⟩

end
end YangMillsUniqueness.Geometry.CocycleGaugeIntrinsicCompletion
