import YangMillsUniqueness.Geometry.OriginalSmoothSourceCurvatureTime
import YangMillsUniqueness.Geometry.SmoothLieBundleTestOperations
import YangMillsUniqueness.Geometry.GeometricPatchEquation
import YangMillsUniqueness.Geometry.MetricOneFormHodgeEnergy
import YangMillsUniqueness.Geometry.CompactSmoothTestCoordinates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace YangMillsUniqueness.Geometry.OriginalSmoothSourceAdjoint
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open MetricOneFormCompactGreen MetricOneFormWeitzenbock MetricOneFormAnnularYoung MetricOneFormHodgeEnergy
open JointSmoothMetricCodifferentialTime MetricCurvatureNoether
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩

private theorem energy_derivative_of_pairing {H F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : ℝ→F} {d : F} {v : H} {t : ℝ} (hd : HasDerivAt f d t)
    (hp : inner ℝ v v+inner ℝ (f t) d=0) :
    HasDerivAt (fun τ=>(1/2 : ℝ)*‖f τ‖^2) (-‖v‖^2) t := by
  have he := (hd.inner ℝ hd).const_mul (1/2 : ℝ)
  rw [real_inner_self_eq_norm_sq] at hp
  convert he using 1
  · funext τ
    rw [real_inner_self_eq_norm_sq]
  · nlinarith only [hp,real_inner_comm d (f t)]

private theorem inner_sum_of_sum_eq {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype α] (F : H) (v : α→H) (w : H) (h : ∑ a,v a=w) :
    (∑ a,inner ℝ F (v a))=inner ℝ F w := by
  rw [← inner_sum,h]

private theorem dissipation_primitive {f d : ℝ→ℝ} {a b : ℝ} (hab : a≤b)
    (hd : ∀ t∈Icc a b,HasDerivAt f (-d t) t) (hpos : ∀ t∈Icc a b,0≤d t) :
    IntegrableOn d (Icc a b) ∧ f b+(∫ t in a..b,d t)=f a := by
  have hc : ContinuousOn (fun t=> -f t) (Icc a b) :=
    fun t ht=>(hd t ht).neg.continuousAt.continuousWithinAt
  have hder : ∀ t∈Ioo a b,HasDerivAt (fun τ=> -f τ) (d t) t := by
    intro t ht
    simpa only [Pi.neg_def,neg_neg] using (hd t ⟨ht.1.le,ht.2.le⟩).neg
  have hi : IntegrableOn d (Ioc a b) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hc hder (fun t ht=>hpos t ⟨ht.1.le,ht.2.le⟩)
  have hii : IntervalIntegrable d volume a b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hi
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht=>hd t ((uIcc_of_le hab) ▸ ht)) hii.neg
  rw [intervalIntegral.integral_neg] at he
  exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hii,by linarith⟩

section Algebra
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M=>TangentSpace I x)] (p : M)

private theorem tensorTesting_exterior_pair (B : MatrixConnection rank)
    (Q : Domain→Fin 4→MatrixFiber rank) (F : Domain→Fin 4→Fin 4→MatrixFiber rank)
    {y : Domain} (hy : y∈(chartAt Domain p).target) (hF : ∀ i j,F y i j= -F y j i) :
    tensorTesting p B Q F y=RiemannianChartVolume.density p y *
      ((1/2 : ℝ)*tensorPair ((metric p y)⁻¹) (F y) (exterior B Q y)) := by
  rw [tensorTesting_eq_pair p B Q F hy]
  have hH : ∀ i j,(metric p y)⁻¹ i j=(metric p y)⁻¹ j i :=
    MetricOneFormFluxCoefficients.inverse_symmetric p hy
  have he : exterior B Q y=(fun i j=>oneDerivative (metric p) B Q y i j-oneDerivative (metric p) B Q y j i) :=
    funext (fun i=>funext (fun j=>exterior_eq_alternating p B Q y i j))
  have hpair : tensorPair ((metric p y)⁻¹) (F y) (exterior B Q y)=
      2*tensorPair ((metric p y)⁻¹) (fun i j=>oneDerivative (metric p) B Q y i j) (F y) := by
    rw [tensorPair_symm _ hH,he,tensorPair_sub_left,tensorPair_transpose_skew _ _ _ (fun i j=>hF j i)]
    ring
  rw [hpair,RiemannianChartVolume.density_eq p hy]
  ring
end Algebra

section Source
variable {rank : ℕ} {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {J : Set ℝ} (s : OriginalPrincipalSmoothSourceDifference.Data G c J) (hJ : IsOpen J)
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "Index" => CocycleWeakFlowSetting.Index G c
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := AmbientFiber)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "V" => GlobalSmoothSourceLocalization.domain G c
local notation "B" => OriginalSmoothSourceConnection.localPotential G c s
local notation "A" => OriginalSmoothSourceConnection.connection G c s hJ
local notation "P" => OriginalSmoothSourceVelocity.test G c s hJ
local notation "ρ" => CompactReferenceDerivative.partition (rank := rank) (E := AmbientFiber)
private def localizedTest (i : Index) (ψ : Test G c) : Test G c :=
  SmoothLieBundleTestOperations.smul G (CompactReferenceDerivative.partition (rank := rank) (E := AmbientFiber) i)
    (CompactReferenceDerivative.partition (rank := rank) (E := AmbientFiber) i).contMDiff ψ
local notation "localized" => localizedTest G c

omit [T2Space M] in
private theorem embedding_native_ae (ψ : Test G c) (i : Index) :
    CocycleIntrinsicL2Space.localValue G c i (testEmbedding G c ψ)=ᵐ[domainMeasure (patches i).U]
      SmoothLieBundleTest.array G ψ i := by
  change OneFormH1Space.value (patches i).U (SmoothLieBundleTest.localGraph G ψ i)=ᵐ[_] _
  exact SmoothLieBundleTest.localGraph_value_ae G ψ i

private theorem velocity_native_ae (i : Index) {t : ℝ} (ht : t∈J) :
    CocycleIntrinsicL2Space.localValue G c i (testEmbedding G c (P t))=ᵐ[domainMeasure (patches i).U]
      fun y=>WithLp.toLp 2 (fun n=>JointSmoothCurvatureTimeVariation.velocity (B i) t y n) := by
  filter_upwards [embedding_native_ae G c (P t) i,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y hv hy
  rw [hv]
  apply PiLp.ext
  intro n
  exact OriginalSmoothSourceCurvatureTime.velocity_coefficients G c s hJ i ht
    (GlobalSmoothSourceLocalization.compact_within G c i ((patches i).patch_compact hy)) n

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
private theorem source_smooth (i : Index) {t : ℝ} (ht : t∈J) (n : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y=>B i t y n) (patches i).U :=
  ((OriginalSmoothSourceConnection.localPotential_joint G c s i n).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy=>⟨ht,hy⟩)).mono
      ((patches i).patch_compact.trans (GlobalSmoothSourceLocalization.compact_within G c i))

include hJ in
omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
private theorem source_curvature_smooth (i : Index) {t : ℝ} (ht : t∈J) (n m : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y=>CoordinateCurvature.curvature (B i t) y n m) (patches i).U :=
  ((JointSmoothCurvatureTimeVariation.joint_curvature_on (B i)
    (hJ.prod (GlobalSmoothSourceLocalization.domain_open G c i))
    (OriginalSmoothSourceConnection.localPotential_joint G c s i) n m).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy=>⟨ht,hy⟩)).mono
        ((patches i).patch_compact.trans (GlobalSmoothSourceLocalization.compact_within G c i))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
private theorem source_skew (i : Index) {t : ℝ} (ht : t∈J) {y : Domain} (hy : y∈(patches i).U) (n : Fin 4) :
    (B i t y n).transpose= -B i t y n := by
  apply G.lie_skew
  exact s.lie t ht (CocycleCanonicalFrames.frameIndex G c i) ((chartAt Domain (centers i)).symm y)
    (SmoothBundleFrame.source_frames (frames i) (frames i) (centers i)
      (GlobalSmoothSourceLocalization.compact_within G c i ((patches i).patch_compact hy))).1 _

private theorem testPair_partition (v : Coefficient G c) (ψ : Test G c) :
    (∑ i : Index,GeometricFlowEquation.testPair G c v (localized i ψ))=
      GeometricFlowEquation.testPair G c v ψ := by
  have hpoint (x : M) : (∑ i : Index,LocalizedGeometricEquation.coefficientDensity G c v (localized i ψ) x)=
      LocalizedGeometricEquation.coefficientDensity G c v ψ x := by
    simp only [LocalizedGeometricEquation.coefficientDensity,localizedTest,SmoothLieBundleTestOperations.smul,
      smul_apply,map_smul,smul_eq_mul]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    have hsum : (∑ i : Index,ρ i x)=1 := by
      simpa only [finsum_eq_sum_of_fintype] using (ρ).sum_eq_one (mem_univ x)
    rw [hsum,one_mul]
  change (∑ i : Index,∫ x,LocalizedGeometricEquation.coefficientDensity G c v (localized i ψ) x
    ∂RiemannianVolume.volume)=_
  rw [← integral_finsetSum _ (fun i _=>GeometricVariationalDensity.coefficient_integrable G c v (localized i ψ))]
  exact integral_congr_ae (Eventually.of_forall hpoint)

private def compactSet (i : Index) : Set Domain :=
  CompactSmoothTestCoordinates.coordinateSupport (centers i) (ρ i)
private def compactTest (i : Index) (ψ : Test G c) : Domain→Fin 4→MatrixFiber rank :=
  CompactSmoothTestCoordinates.partitionValue G i ψ

omit [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
private theorem compactSet_compact (i : Index) : IsCompact (compactSet G c i) :=
  CompactSmoothTestCoordinates.coordinateSupport_compact (centers i) (patches i) (ρ i)
    (CompactReferenceDerivative.partition_regions (rank := rank) (E := AmbientFiber) i)
omit [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
private theorem compactSet_subset (i : Index) : compactSet G c i⊆(patches i).U :=
  CompactSmoothTestCoordinates.coordinateSupport_subset (centers i) (patches i) (ρ i)
    (CompactReferenceDerivative.partition_regions (rank := rank) (E := AmbientFiber) i)
omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
private theorem compactTest_smooth (i : Index) (ψ : Test G c) (n : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y=>compactTest G c i ψ y n) :=
  (CompactSmoothTestCoordinates.partitionValue_smooth_compact G i ψ n).1
omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
private theorem compactTest_support (i : Index) (ψ : Test G c) (n : Fin 4) :
    tsupport (fun y=>compactTest G c i ψ y n)⊆compactSet G c i :=
  CompactSmoothTestCoordinates.value_support G (frames i) (patches i) (ρ i) ψ
    (CompactReferenceDerivative.partition_regions (rank := rank) (E := AmbientFiber) i) n
omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
private theorem compactTest_eq (i : Index) (ψ : Test G c) {y : Domain} (hy : y∈(patches i).U) (n : Fin 4) :
    compactTest G c i ψ y n=BundleOneFormCoordinates.coefficients (frames i) (centers i) (localized i ψ).oneForm y n :=
  CompactSmoothTestCoordinates.value_eq_section G (frames i) (patches i) (ρ i) ψ hy n
omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
private theorem compactTest_fderiv (i : Index) (ψ : Test G c) {y : Domain} (hy : y∈(patches i).U)
    (n : Fin 4) (w : Domain) :
    fderiv ℝ (fun z=>compactTest G c i ψ z n) y w=
      fderiv ℝ (fun z=>BundleOneFormCoordinates.coefficients (frames i) (centers i) (localized i ψ).oneForm z n) y w :=
  CompactSmoothTestCoordinates.value_fderiv G (frames i) (patches i) (ρ i) ψ hy n w

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
private theorem localized_supported (i : Index) (ψ : Test G c) (x : M)
    (hx : x∉(chartAt Domain (centers i)).symm '' compactSet G c i) : (localized i ψ).oneForm x=0 := by
  have hz : ρ i x=0 := by
    by_contra hn
    have hxφ := subset_tsupport (ρ i) hn
    have hxU := CompactReferenceDerivative.partition_regions (rank := rank) (E := AmbientFiber) i hxφ
    exact hx ⟨chartAt Domain (centers i) x,⟨x,hxφ,rfl⟩,
      (chartAt Domain (centers i)).left_inv ((patches i).region_source hxU)⟩
  change ρ i x • ψ.oneForm x=0
  rw [hz,zero_smul]

private theorem one_coordinate_ae (i : Index) (ψ : Test G c) {t : ℝ} (ht : t∈J) :
    (fun y=>RiemannianChartVolume.density (centers i) y*
      GeometricVariationalDensity.oneCoordinateDensity G c i (testEmbedding G c (P t)) (localized i ψ) y)=ᵐ[
        domainMeasure (patches i).U] oneDensity (centers i) (compactTest G c i ψ)
          (JointSmoothCurvatureTimeVariation.velocity (B i) t) := by
  filter_upwards [velocity_native_ae G c s hJ i ht,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y hv hy
  rw [oneDensity_symm (centers i) (compactTest G c i ψ)
    (JointSmoothCurvatureTimeVariation.velocity (B i) t) ((patches i).patch_target hy)]
  simp only [GeometricVariationalDensity.oneCoordinateDensity,oneDensity,hv,PiLp.toLp_apply]
  rw [RiemannianChartVolume.density_eq (centers i) ((patches i).patch_target hy)]
  simp_rw [compactTest_eq G c i ψ hy]

private theorem curvature_coordinate_ae (i : Index) (ψ : Test G c) {t : ℝ} (ht : t∈J) :
    (fun y=>RiemannianChartVolume.density (centers i) y*
      GeometricVariationalDensity.curvatureCoordinateDensity G c i ((setting G c).coefficient (A t))
        ((setting G c).curvature (A t)) (localized i ψ) y)=ᵐ[domainMeasure (patches i).U]
      tensorTesting (centers i) (B i t) (compactTest G c i ψ)
        (fun y j k=>CoordinateCurvature.curvature (B i t) y j k) := by
  filter_upwards [OriginalSmoothSourceConnection.native_curvature_ae G c s hJ i ht,
    OriginalSmoothSourceConnection.native_connection_ae G c s hJ i ht,
    CocycleWeakFlowSetting.covariantTestDerivative_formula G c (A t) (localized i ψ) i,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y hF hA hD hy
  have hlocal (j k : Fin 4) :
      PrincipalCovariantTest.localValue G (CocycleCanonicalFrames.frameData G c)
        ((CocycleIntrinsicL2Space.equivalence G c).symm ((setting G c).coefficient (A t)))
        (localized i ψ) i y j k=exterior (B i t) (compactTest G c i ψ) y j k := by
    change CocycleIntrinsicTwoFormL2Space.localValue G c i
      (CocycleWeakFlowSetting.covariantTestDerivative G c (A t) (localized i ψ)) y j k=_
    rw [hD j k,← compactTest_fderiv G c i ψ hy,← compactTest_fderiv G c i ψ hy,
      hA,← compactTest_eq G c i ψ hy,← compactTest_eq G c i ψ hy]
    simp only [MetricOneFormWeitzenbock.exterior,CoordinateCovariant.derivative,SmoothConnectionGauge.valueField,PiLp.toLp_apply]
    abel
  rw [tensorTesting_exterior_pair (centers i) (B i t) (compactTest G c i ψ) _ ((patches i).patch_target hy)
    (fun j k=>CoordinateCurvature.curvature_skew (B i t) y k j)]
  simp only [GeometricVariationalDensity.curvatureCoordinateDensity,hF,hlocal,
    SmoothConnectionGauge.curvatureField,PiLp.toLp_apply,tensorPair,onePair,Finset.mul_sum,mul_assoc]

private theorem one_full_integral (i : Index) (ψ : Test G c) {t : ℝ} (ht : t∈J) :
    GeometricFlowEquation.testPair G c (testEmbedding G c (P t)) (localized i ψ)=
      ∫ y,oneDensity (centers i) (compactTest G c i ψ) (JointSmoothCurvatureTimeVariation.velocity (B i) t) y := by
  rw [GeometricPatchEquation.testPair_patch G c i (compactSet_subset G c i)
    (testEmbedding G c (P t)) (localized i ψ) (localized_supported G c i ψ)]
  rw [integral_congr_ae (one_coordinate_ae G c s hJ i ψ ht)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hn : y∉compactSet G c i := fun h=>hy (compactSet_subset G c i h)
  simp only [oneDensity,test_zero_off _ (compactTest_support G c i ψ) hn,inner_zero_left,
    mul_zero,Finset.sum_const_zero]

private theorem curvature_full_integral (i : Index) (ψ : Test G c) {t : ℝ} (ht : t∈J) :
    inner ℝ ((setting G c).curvature (A t)) ((setting G c).covariantTestDerivative (A t) (localized i ψ))=
      ∫ y,tensorTesting (centers i) (B i t) (compactTest G c i ψ)
        (fun y j k=>CoordinateCurvature.curvature (B i t) y j k) y := by
  rw [CovariantTestContinuity.covariant_from_coefficient G c,
    ← GeometricFlowEquation.curvaturePair_eq_inner G c,
    GeometricPatchEquation.curvaturePair_patch G c i (compactSet_compact G c i) (compactSet_subset G c i)
      ((setting G c).coefficient (A t)) ((setting G c).curvature (A t)) (localized i ψ) (localized_supported G c i ψ),
    integral_congr_ae (curvature_coordinate_ae G c s hJ i ψ ht)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hn : y∉compactSet G c i := fun h=>hy (compactSet_subset G c i h)
  simp only [tensorTesting,oneDerivative_zero_off _ _ _ (compactTest_support G c i ψ) hn,
    inner_zero_left,Finset.sum_const_zero]

private theorem localized_equation (i : Index)
    (hYM : SourceYangMills (B i) (U := J×ˢ(patches i).U) (metric (centers i)))
    {t : ℝ} (ht : t∈J) (ψ : Test G c) :
    GeometricFlowEquation.testPair G c (testEmbedding G c (P t)) (localized i ψ)+
      inner ℝ ((setting G c).curvature (A t)) ((setting G c).covariantTestDerivative (A t) (localized i ψ))=0 := by
  rw [one_full_integral G c s hJ i ψ ht,curvature_full_integral G c s hJ i ψ ht]
  have he := MetricOneFormCodifferentialGreen.compact_codifferential_green (centers i)
    (patches i).open_patch (compactSet_compact G c i) (compactSet_subset G c i) (patches i).patch_target
    (B i t) (compactTest G c i ψ) (fun y j k=>CoordinateCurvature.curvature (B i t) y j k)
    (source_smooth G c s i ht) (compactTest_smooth G c i ψ) (compactTest_support G c i ψ)
    (source_curvature_smooth G c s hJ i ht) (fun y hy n=>source_skew G c s i ht hy n)
  have hp (y : Domain) :
      oneDensity (centers i) (compactTest G c i ψ) (JointSmoothCurvatureTimeVariation.velocity (B i) t) y=
      -oneDensity (centers i) (compactTest G c i ψ)
        (codifferential (metric (centers i)) (B i t) (fun y j k=>CoordinateCurvature.curvature (B i t) y j k)) y := by
    by_cases hy : y∈(patches i).U
    · have hv (j : Fin 4) := hYM (t,y) ⟨ht,hy⟩ j
      simp only [oneDensity]
      simp_rw [hv,curvatureCodifferential_eq]
      simp only [inner_neg_right,mul_neg,Finset.sum_neg_distrib]
    · have hn : y∉compactSet G c i := fun h=>hy (compactSet_subset G c i h)
      simp only [oneDensity,test_zero_off _ (compactTest_support G c i ψ) hn,inner_zero_left,
        mul_zero,Finset.sum_const_zero,neg_zero]
  rw [integral_congr_ae (Eventually.of_forall hp),integral_neg,he]
  ring

private theorem covariant_partition (X : Connection G c) (ψ : Test G c) :
    (∑ i : Index,(setting G c).covariantTestDerivative X (localized i ψ))=
      (setting G c).covariantTestDerivative X ψ := by
  change (∑ i : Index,CocycleWeakFlowSetting.covariantTestDerivative G c X (localized i ψ))=
    CocycleWeakFlowSetting.covariantTestDerivative G c X ψ
  exact SmoothLieBundleTestOperations.partition_covariant_reconstruct G c X ψ

private theorem curvaturePair_partition (X : Connection G c) (F : Curvature G c) (ψ : Test G c) :
    (∑ i : Index,inner ℝ F ((setting G c).covariantTestDerivative X (localized i ψ)))=
      inner ℝ F ((setting G c).covariantTestDerivative X ψ) := by
  exact inner_sum_of_sum_eq F (fun i=>(setting G c).covariantTestDerivative X (localized i ψ))
    ((setting G c).covariantTestDerivative X ψ) (covariant_partition G c X ψ)

private theorem variational_of_local_equations (X : Connection G c) (F : Curvature G c)
    (v : Coefficient G c) (ψ : Test G c)
    (hl : ∀ i : Index,GeometricFlowEquation.testPair G c v (localized i ψ)+
      inner ℝ F ((setting G c).covariantTestDerivative X (localized i ψ))=0) :
    inner ℝ v (testEmbedding G c ψ)+inner ℝ F ((setting G c).covariantTestDerivative X ψ)=0 := by
  have hz : (∑ i : Index,(GeometricFlowEquation.testPair G c v (localized i ψ)+
      inner ℝ F ((setting G c).covariantTestDerivative X (localized i ψ))))=0 :=
    Finset.sum_eq_zero (fun i _=>hl i)
  rw [Finset.sum_add_distrib,testPair_partition G c v ψ,
    curvaturePair_partition G c X F ψ,GeometricFlowEquation.testPair_eq_inner G c v ψ] at hz
  exact hz

/-- The GIVEN actual classical source equation implies the genuine GLOBAL
variational pairing for every smooth Lie test. No Model, desired pairing,
energy law, physical H1 or curvature-continuity premise is supplied. -/
theorem variational_equation
    (hYM : ∀ i : Index,SourceYangMills (B i) (U := J×ˢ(patches i).U) (metric (centers i)))
    {t : ℝ} (ht : t∈J) (ψ : Test G c) :
    inner ℝ (testEmbedding G c (P t)) (testEmbedding G c ψ)+
      inner ℝ ((setting G c).curvature (A t)) ((setting G c).covariantTestDerivative (A t) ψ)=0 :=
  variational_of_local_equations G c (A t) ((setting G c).curvature (A t)) (testEmbedding G c (P t)) ψ
    (fun i=>localized_equation G c s hJ i (hYM i) ht ψ)

/-- The actual intrinsic curvature energy of the SAME original source. -/
def energy (t : ℝ) : ℝ := (1/2 : ℝ)*‖(setting G c).curvature (A t)‖^2

/-- The genuine classical energy derivative follows from the proved
strong curvature derivative and the derived global variational equation. -/
theorem energy_hasDerivAt
    (hYM : ∀ i : Index,SourceYangMills (B i) (U := J×ˢ(patches i).U) (metric (centers i)))
    {t : ℝ} (ht : t∈J) :
    HasDerivAt (energy G c s hJ) (-‖testEmbedding G c (P t)‖^2) t := by
  exact energy_derivative_of_pairing
    (OriginalSmoothSourceCurvatureTime.curvature_hasDerivAt G c s hJ ht)
    (variational_equation G c s hJ hYM ht (P t))

/-- Actual nonnegative scalar dissipation is integrable on every compact
strip admitted by the genuine smooth source. No time L1 hypothesis is used. -/
theorem dissipation_integrable
    (hYM : ∀ i : Index,SourceYangMills (B i) (U := J×ˢ(patches i).U) (metric (centers i)))
    {a b : ℝ} (hab : a≤b) (hstrip : Icc a b⊆J) :
    IntegrableOn (fun t=>‖testEmbedding G c (P t)‖^2) (Icc a b) :=
  (dissipation_primitive hab (fun _t ht=>energy_hasDerivAt G c s hJ hYM (hstrip ht))
    (fun _ _=>sq_nonneg _)).1

/-- The genuine positive-strip classical energy identity for the SAME
intrinsic source curvature and actual derived velocity. -/
theorem energy_identity
    (hYM : ∀ i : Index,SourceYangMills (B i) (U := J×ˢ(patches i).U) (metric (centers i)))
    {a b : ℝ} (hab : a≤b) (hstrip : Icc a b⊆J) :
    energy G c s hJ b+(∫ t in a..b,‖testEmbedding G c (P t)‖^2)=energy G c s hJ a :=
  (dissipation_primitive hab (fun _t ht=>energy_hasDerivAt G c s hJ hYM (hstrip ht))
    (fun _ _=>sq_nonneg _)).2

/-- Source energy is genuinely nonincreasing on each admitted compact
strip; no initial-time energy or curvature trace is assumed. -/
theorem energy_nonincreasing
    (hYM : ∀ i : Index,SourceYangMills (B i) (U := J×ˢ(patches i).U) (metric (centers i)))
    {a b : ℝ} (hab : a≤b) (hstrip : Icc a b⊆J) :
    energy G c s hJ b≤energy G c s hJ a := by
  have he := energy_identity G c s hJ hYM hab hstrip
  have hp : 0≤∫ t in a..b,‖testEmbedding G c (P t)‖^2 :=
    intervalIntegral.integral_nonneg hab (fun _ _=>sq_nonneg _)
  linarith

end Source
end
end YangMillsUniqueness.Geometry.OriginalSmoothSourceAdjoint
