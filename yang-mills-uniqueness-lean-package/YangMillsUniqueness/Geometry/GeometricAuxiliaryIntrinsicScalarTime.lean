import YangMillsUniqueness.Geometry.IntrinsicCurvatureTimeFields
import YangMillsUniqueness.Geometry.IntrinsicWeightedScalarEnergy
import YangMillsUniqueness.Geometry.GeometricAuxiliaryIntrinsicScalarEnergy
import YangMillsUniqueness.Geometry.MetricPatchGlobalIntegral
import Mathlib.Geometry.Manifold.PartitionOfUnity

namespace YangMillsUniqueness.Geometry.GeometricAuxiliaryIntrinsicScalarTime
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open IntrinsicFourTensorChartTransport IntrinsicNodeSourceIndependence
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

section Native
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)
  {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (hBU : ball b r⊆s.U) (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t))
  (hr : 0<r) (φ : Domain → ℝ) (hφ : ContinuousOn φ (chartAt Domain p).target)
local notation "μ" => domainMeasure (ball b r)
local notation "sb" => MetricPatchSubdomain.patch s isOpen_ball hBU

def firstArray (t : ℝ) (z : IntrinsicWeightedScalarEnergy.Triple) : Lp (MatrixFiber rank) 2 μ :=
  IntrinsicCurvatureTimeFields.first s hBU O hpositive hr z.2.1 z.2.2 z.1 t

def secondArray (t : ℝ) (z : IntrinsicWeightedScalarEnergy.Four) : Lp (MatrixFiber rank) 2 μ :=
  NodeHigherCovariantCurvatureRegularity.component z.1
    (IntrinsicCurvatureTimeFields.second s hBU O hpositive hr z.2.2.1 z.2.2.2 z.2.1 t)

theorem firstArray_stronglyMeasurable (z : IntrinsicWeightedScalarEnergy.Triple) :
    StronglyMeasurable (fun t => firstArray s hBU O hpositive hr t z) :=
  IntrinsicCurvatureTimeFields.first_stronglyMeasurable s hBU O hpositive hr z.2.1 z.2.2 z.1

theorem secondArray_stronglyMeasurable (z : IntrinsicWeightedScalarEnergy.Four) :
    StronglyMeasurable (fun t => secondArray s hBU O hpositive hr t z) :=
  ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) z.1).compLpL 2 μ).continuous.comp_stronglyMeasurable
    (IntrinsicCurvatureTimeFields.second_stronglyMeasurable s hBU O hpositive hr z.2.2.1 z.2.2.2 z.2.1)

def nativeFirstEnergy (t : ℝ) : ℝ :=
  IntrinsicWeightedScalarEnergy.threeEnergy sb φ hφ (firstArray s hBU O hpositive hr t)
def nativeSecondEnergy (t : ℝ) : ℝ :=
  IntrinsicWeightedScalarEnergy.fourEnergy sb φ hφ (secondArray s hBU O hpositive hr t)

theorem nativeFirstEnergy_stronglyMeasurable : StronglyMeasurable (nativeFirstEnergy s hBU O hpositive hr φ hφ) :=
  IntrinsicWeightedScalarEnergy.threeEnergy_stronglyMeasurable sb φ hφ _ (firstArray_stronglyMeasurable s hBU O hpositive hr)
theorem nativeSecondEnergy_stronglyMeasurable : StronglyMeasurable (nativeSecondEnergy s hBU O hpositive hr φ hφ) :=
  IntrinsicWeightedScalarEnergy.fourEnergy_stronglyMeasurable sb φ hφ _ (secondArray_stronglyMeasurable s hBU O hpositive hr)

theorem nativeFirstEnergy_source {t : ℝ} (ht : t∈Ioc 0 T) (Q : NodeSource (O.node (projIcc 0 T hT.le t))) :
    nativeFirstEnergy s hBU O hpositive hr φ hφ t=
      ∫ x,RiemannianChartVolume.density p x*φ x*firstSourceDensity (p := p) Q.image x ∂μ := by
  rw [nativeFirstEnergy,IntrinsicWeightedScalarEnergy.threeEnergy_eq_integral]
  simp_rw [firstArray,IntrinsicCurvatureTimeFields.first_at s hBU O hpositive hr ht Q]
  apply integral_congr_ae
  filter_upwards [nodeFirstDensity_source_ae s hBU _ Q.gauge Q.image Q.smooth Q.equation hr] with x hx
  exact congrArg (fun z : ℝ => RiemannianChartVolume.density p x*φ x*z) hx

theorem nativeSecondEnergy_source {t : ℝ} (ht : t∈Ioc 0 T) (Q : NodeSource (O.node (projIcc 0 T hT.le t))) :
    nativeSecondEnergy s hBU O hpositive hr φ hφ t=
      ∫ x,RiemannianChartVolume.density p x*φ x*IntrinsicFourTensorEnergy.sourceDensity (p := p) Q.image x ∂μ := by
  rw [nativeSecondEnergy,IntrinsicWeightedScalarEnergy.fourEnergy_eq_integral]
  simp_rw [secondArray,IntrinsicCurvatureTimeFields.second_at s hBU O hpositive hr ht Q]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun n : Fin 4 => ae_all_iff.mpr (fun k : Fin 4 =>
      ae_all_iff.mpr (fun i : Fin 4 => ae_all_iff.mpr (fun j : Fin 4 =>
        NodeHigherCovariantCurvatureRegularity.component_ae n
          (NodeIntrinsicCurvatureDerivative.secondMetric s hBU _ Q.gauge Q.image Q.smooth i j k))))),
    IntrinsicFourTensorEnergyTransport.nativeEnergy_source_ae p s hBU _ Q.gauge Q.image Q.smooth Q.equation hr] with x hc hs
  have he : (fun n k i j => NodeHigherCovariantCurvatureRegularity.component n
      (NodeIntrinsicCurvatureDerivative.secondMetric s hBU _ Q.gauge Q.image Q.smooth i j k) x)=
      fun n k i j => NodeIntrinsicCurvatureDerivative.secondMetric s hBU _ Q.gauge Q.image Q.smooth i j k x n :=
    funext (fun n => funext (fun k => funext (fun i => funext (fun j => hc n k i j))))
  rw [he]
  exact congrArg (fun z : ℝ => RiemannianChartVolume.density p x*φ x*z) hs

theorem nativeFirstEnergy_source_Icc (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (Q : NodeSource (O.node t)) :
    nativeFirstEnergy s hBU O hpositive hr φ hφ t=
      ∫ x,RiemannianChartVolume.density p x*φ x*firstSourceDensity (p := p) Q.image x ∂μ := by
  have h := nativeFirstEnergy_source s hBU O hpositive hr φ hφ (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩)
  rw [projIcc_of_mem hT.le t.property] at h
  exact h Q

theorem nativeSecondEnergy_source_Icc (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (Q : NodeSource (O.node t)) :
    nativeSecondEnergy s hBU O hpositive hr φ hφ t=
      ∫ x,RiemannianChartVolume.density p x*φ x*IntrinsicFourTensorEnergy.sourceDensity (p := p) Q.image x ∂μ := by
  have h := nativeSecondEnergy_source s hBU O hpositive hr φ hφ (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩)
  rw [projIcc_of_mem hT.le t.property] at h
  exact h Q

theorem nativeFirstEnergy_zero {t : ℝ} (ht : t∉Ioc 0 T) : nativeFirstEnergy s hBU O hpositive hr φ hφ t=0 := by
  have he : firstArray s hBU O hpositive hr t=(fun _ : IntrinsicWeightedScalarEnergy.Triple => 0) :=
    funext (fun z => IntrinsicCurvatureTimeFields.first_zero s hBU O hpositive hr ht z.2.1 z.2.2 z.1)
  change IntrinsicWeightedScalarEnergy.threeEnergy sb φ hφ _=0
  rw [he,IntrinsicWeightedScalarEnergy.threeEnergy_zero]
theorem nativeSecondEnergy_zero {t : ℝ} (ht : t∉Ioc 0 T) : nativeSecondEnergy s hBU O hpositive hr φ hφ t=0 := by
  have he : secondArray s hBU O hpositive hr t=(fun _ : IntrinsicWeightedScalarEnergy.Four => 0) := by
    funext z
    simp only [secondArray,IntrinsicCurvatureTimeFields.second_zero s hBU O hpositive hr ht,
      NodeHigherCovariantCurvatureRegularity.component,map_zero]
  change IntrinsicWeightedScalarEnergy.fourEnergy sb φ hφ _=0
  rw [he,IntrinsicWeightedScalarEnergy.fourEnergy_zero]
end Native

section Auxiliary
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (δ : ℝ) (hδ : 0<δ) {T : ℝ} {z : Initial G c}
  (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)

abbrev Family := UniformParentCubicRealization.Family G c δ hδ u v

theorem domain_eq (a : Family G c δ hδ u v) : UniformParentCubicRealization.domain G c δ hδ u v a=
    (GeometricBallSmoothEquation.patch G c a.1 (UniformParentCubicRealization.inside G c δ hδ u v a)).region := rfl

theorem exists_partition : ∃ ρ : SmoothPartitionOfUnity (Family G c δ hδ u v) I M univ,
    ρ.IsSubordinate (UniformParentCubicRealization.domain G c δ hδ u v) := by
  apply SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ _
    (fun a => (GeometricBallSmoothEquation.patch G c a.1 (UniformParentCubicRealization.inside G c δ hδ u v a)).region_open)
  intro x _
  exact mem_iUnion.mpr (UniformParentCubicRealization.covers G c δ hδ u v x)

def partition : SmoothPartitionOfUnity (Family G c δ hδ u v) I M univ :=
  Classical.choose (exists_partition G c δ hδ u v)

theorem partition_subordinate : (partition G c δ hδ u v).IsSubordinate (UniformParentCubicRealization.domain G c δ hδ u v) :=
  Classical.choose_spec (exists_partition G c δ hδ u v)

def coefficient (a : Family G c δ hδ u v) (x : Domain) : ℝ :=
  partition G c δ hδ u v a ((chartAt Domain (CompactBundleCover.centers a.1)).symm x)

theorem coefficient_continuous (a : Family G c δ hδ u v) :
    ContinuousOn (coefficient G c δ hδ u v a) (chartAt Domain (CompactBundleCover.centers a.1)).target :=
  (partition G c δ hδ u v a).contMDiff.continuous.comp_continuousOn
    (chartAt Domain (CompactBundleCover.centers a.1)).continuousOn_symm

theorem integrable_weight (f : M → ℝ) (hf : Integrable f RiemannianVolume.volume) (a : Family G c δ hδ u v) :
    Integrable (fun x => partition G c δ hδ u v a x*f x) RiemannianVolume.volume :=
  hf.bdd_mul (c := 1) (partition G c δ hδ u v a).contMDiff.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg ((partition G c δ hδ u v).nonneg a x)]
      exact (partition G c δ hδ u v).le_one a x)

theorem integral_weight_region (f : M → ℝ) (a : Family G c δ hδ u v) :
    (∫ x,partition G c δ hδ u v a x*f x ∂RiemannianVolume.volume)=
      ∫ x in UniformParentCubicRealization.domain G c δ hδ u v a,partition G c δ hδ u v a x*f x ∂RiemannianVolume.volume := by
  rw [domain_eq,←integral_indicator
    (GeometricBallSmoothEquation.patch G c a.1 (UniformParentCubicRealization.inside G c δ hδ u v a)).region_open.measurableSet]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change partition G c δ hδ u v a x*f x=(UniformParentCubicRealization.domain G c δ hδ u v a).indicator
      (fun x => partition G c δ hδ u v a x*f x) x
    by_cases hx : x∈UniformParentCubicRealization.domain G c δ hδ u v a
    · rw [indicator_of_mem hx]
    · have hw : partition G c δ hδ u v a x=0 :=
        image_eq_zero_of_notMem_tsupport (fun hs => hx (partition_subordinate G c δ hδ u v a hs))
      simp only [indicator_of_notMem hx,hw,zero_mul])

theorem partition_integral (f : M → ℝ) (hf : Integrable f RiemannianVolume.volume) :
    (∫ x,f x ∂RiemannianVolume.volume)=∑ a : Family G c δ hδ u v,
      ∫ x in UniformParentCubicRealization.domain G c δ hδ u v a,partition G c δ hδ u v a x*f x ∂RiemannianVolume.volume := by
  calc
    _ = ∫ x,(∑ a : Family G c δ hδ u v,partition G c δ hδ u v a x*f x) ∂RiemannianVolume.volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by
        have hsum : (∑ a : Family G c δ hδ u v,partition G c δ hδ u v a x)=1 := by
          simpa only [finsum_eq_sum_of_fintype] using (partition G c δ hδ u v).sum_eq_one (mem_univ x)
        change f x=∑ a : Family G c δ hδ u v,partition G c δ hδ u v a x*f x
        rw [←Finset.sum_mul,hsum,one_mul])
    _ = ∑ a : Family G c δ hδ u v,∫ x,partition G c δ hδ u v a x*f x ∂RiemannianVolume.volume :=
      integral_finsetSum _ (fun a _ => integrable_weight G c δ hδ u v f hf a)
    _ = _ := Finset.sum_congr rfl (fun a _ => integral_weight_region G c δ hδ u v f a)

def localFirstTime (k : Bool) (a : Family G c δ hδ u v) : ℝ → ℝ :=
  nativeFirstEnergy (CompactBundleCover.patches a.1) (UniformParentCubicRealization.inside G c δ hδ u v a)
    (GeometricAuxiliaryIntrinsicScalarEnergy.output G c δ hδ u v hT orbitU orbitV k a)
    (GeometricAuxiliaryIntrinsicScalarEnergy.positive_orbit G c δ hδ u v orbitU orbitV k a)
    (UniformParentCubicRealization.positive G c δ hδ u v a) (coefficient G c δ hδ u v a) (coefficient_continuous G c δ hδ u v a)
def localSecondTime (k : Bool) (a : Family G c δ hδ u v) : ℝ → ℝ :=
  nativeSecondEnergy (CompactBundleCover.patches a.1) (UniformParentCubicRealization.inside G c δ hδ u v a)
    (GeometricAuxiliaryIntrinsicScalarEnergy.output G c δ hδ u v hT orbitU orbitV k a)
    (GeometricAuxiliaryIntrinsicScalarEnergy.positive_orbit G c δ hδ u v orbitU orbitV k a)
    (UniformParentCubicRealization.positive G c δ hδ u v a) (coefficient G c δ hδ u v a) (coefficient_continuous G c δ hδ u v a)

theorem localFirstTime_stronglyMeasurable (k : Bool) (a : Family G c δ hδ u v) :
    StronglyMeasurable (localFirstTime G c δ hδ u v hT orbitU orbitV k a) :=
  nativeFirstEnergy_stronglyMeasurable _ _ _ _ _ _ _
theorem localSecondTime_stronglyMeasurable (k : Bool) (a : Family G c δ hδ u v) :
    StronglyMeasurable (localSecondTime G c δ hδ u v hT orbitU orbitV k a) :=
  nativeSecondEnergy_stronglyMeasurable _ _ _ _ _ _ _

def firstTime (k : Bool) (t : ℝ) : ℝ := ∑ a : Family G c δ hδ u v,localFirstTime G c δ hδ u v hT orbitU orbitV k a t
def secondTime (k : Bool) (t : ℝ) : ℝ := ∑ a : Family G c δ hδ u v,localSecondTime G c δ hδ u v hT orbitU orbitV k a t

theorem firstTime_stronglyMeasurable (k : Bool) : StronglyMeasurable (firstTime G c δ hδ u v hT orbitU orbitV k) :=
  Finset.stronglyMeasurable_fun_sum Finset.univ (fun a _ => localFirstTime_stronglyMeasurable G c δ hδ u v hT orbitU orbitV k a)
theorem secondTime_stronglyMeasurable (k : Bool) : StronglyMeasurable (secondTime G c δ hδ u v hT orbitU orbitV k) :=
  Finset.stronglyMeasurable_fun_sum Finset.univ (fun a _ => localSecondTime_stronglyMeasurable G c δ hδ u v hT orbitU orbitV k a)

theorem first_patch_match (k : Bool) (a : Family G c δ hδ u v) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    localFirstTime G c δ hδ u v hT orbitU orbitV k a t=
      ∫ x in UniformParentCubicRealization.domain G c δ hδ u v a,partition G c δ hδ u v a x*
        GeometricAuxiliaryIntrinsicScalarEnergy.firstDensity G c δ hδ u v hT orbitU orbitV k t ht x ∂RiemannianVolume.volume := by
  let Q := GeometricAuxiliaryIntrinsicScalarEnergy.witness G c δ hδ u v hT orbitU orbitV k a t ht
  have hn := nativeFirstEnergy_source_Icc (CompactBundleCover.patches a.1) (UniformParentCubicRealization.inside G c δ hδ u v a)
    (GeometricAuxiliaryIntrinsicScalarEnergy.output G c δ hδ u v hT orbitU orbitV k a)
    (GeometricAuxiliaryIntrinsicScalarEnergy.positive_orbit G c δ hδ u v orbitU orbitV k a)
    (UniformParentCubicRealization.positive G c δ hδ u v a) (coefficient G c δ hδ u v a)
    (coefficient_continuous G c δ hδ u v a) t ht Q
  have hi := integrable_weight G c δ hδ u v _
    (GeometricAuxiliaryIntrinsicScalarEnergy.first_integrable G c δ hδ u v hT orbitU orbitV k t ht) a
  have hm := MetricPatchGlobalIntegral.integral_on_patch
    (GeometricBallSmoothEquation.patch G c a.1 (UniformParentCubicRealization.inside G c δ hδ u v a)) hi.integrableOn
  rw [←domain_eq G c δ hδ u v a] at hm
  apply hn.trans
  apply Eq.symm
  rw [hm]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  have hx : (chartAt Domain (CompactBundleCover.centers a.1)).symm y∈UniformParentCubicRealization.domain G c δ hδ u v a := ⟨y,hy,rfl⟩
  rw [GeometricAuxiliaryIntrinsicScalarEnergy.firstDensity_eq_local G c δ hδ u v hT orbitU orbitV k a t ht hx]
  change RiemannianChartVolume.density (CompactBundleCover.centers a.1) y*
    (partition G c δ hδ u v a ((chartAt Domain (CompactBundleCover.centers a.1)).symm y)*
      firstSourceDensity (p := CompactBundleCover.centers a.1) Q.image
        (chartAt Domain (CompactBundleCover.centers a.1) ((chartAt Domain (CompactBundleCover.centers a.1)).symm y)))=_
  rw [(chartAt Domain (CompactBundleCover.centers a.1)).right_inv
    ((CompactBundleCover.patches a.1).patch_target (UniformParentCubicRealization.inside G c δ hδ u v a hy))]
  exact (mul_assoc _ _ _).symm

theorem second_patch_match (k : Bool) (a : Family G c δ hδ u v) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    localSecondTime G c δ hδ u v hT orbitU orbitV k a t=
      ∫ x in UniformParentCubicRealization.domain G c δ hδ u v a,partition G c δ hδ u v a x*
        GeometricAuxiliaryIntrinsicScalarEnergy.secondDensity G c δ hδ u v hT orbitU orbitV k t ht x ∂RiemannianVolume.volume := by
  let Q := GeometricAuxiliaryIntrinsicScalarEnergy.witness G c δ hδ u v hT orbitU orbitV k a t ht
  have hn := nativeSecondEnergy_source_Icc (CompactBundleCover.patches a.1) (UniformParentCubicRealization.inside G c δ hδ u v a)
    (GeometricAuxiliaryIntrinsicScalarEnergy.output G c δ hδ u v hT orbitU orbitV k a)
    (GeometricAuxiliaryIntrinsicScalarEnergy.positive_orbit G c δ hδ u v orbitU orbitV k a)
    (UniformParentCubicRealization.positive G c δ hδ u v a) (coefficient G c δ hδ u v a)
    (coefficient_continuous G c δ hδ u v a) t ht Q
  have hi := integrable_weight G c δ hδ u v _
    (GeometricAuxiliaryIntrinsicScalarEnergy.second_integrable G c δ hδ u v hT orbitU orbitV k t ht) a
  have hm := MetricPatchGlobalIntegral.integral_on_patch
    (GeometricBallSmoothEquation.patch G c a.1 (UniformParentCubicRealization.inside G c δ hδ u v a)) hi.integrableOn
  rw [←domain_eq G c δ hδ u v a] at hm
  apply hn.trans
  apply Eq.symm
  rw [hm]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  have hx : (chartAt Domain (CompactBundleCover.centers a.1)).symm y∈UniformParentCubicRealization.domain G c δ hδ u v a := ⟨y,hy,rfl⟩
  rw [GeometricAuxiliaryIntrinsicScalarEnergy.secondDensity_eq_local G c δ hδ u v hT orbitU orbitV k a t ht hx]
  change RiemannianChartVolume.density (CompactBundleCover.centers a.1) y*
    (partition G c δ hδ u v a ((chartAt Domain (CompactBundleCover.centers a.1)).symm y)*
      IntrinsicFourTensorEnergy.sourceDensity (p := CompactBundleCover.centers a.1) Q.image
        (chartAt Domain (CompactBundleCover.centers a.1) ((chartAt Domain (CompactBundleCover.centers a.1)).symm y)))=_
  rw [(chartAt Domain (CompactBundleCover.centers a.1)).right_inv
    ((CompactBundleCover.patches a.1).patch_target (UniformParentCubicRealization.inside G c δ hδ u v a hy))]
  exact (mul_assoc _ _ _).symm

theorem firstTime_at (k : Bool) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    firstTime G c δ hδ u v hT orbitU orbitV k t=
      GeometricAuxiliaryIntrinsicScalarEnergy.firstEnergy G c δ hδ u v hT orbitU orbitV k t ht := by
  have h := partition_integral G c δ hδ u v _
    (GeometricAuxiliaryIntrinsicScalarEnergy.first_integrable G c δ hδ u v hT orbitU orbitV k t ht)
  exact (Finset.sum_congr rfl (fun a _ => first_patch_match G c δ hδ u v hT orbitU orbitV k a t ht)).trans h.symm

theorem secondTime_at (k : Bool) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    secondTime G c δ hδ u v hT orbitU orbitV k t=
      GeometricAuxiliaryIntrinsicScalarEnergy.secondEnergy G c δ hδ u v hT orbitU orbitV k t ht := by
  have h := partition_integral G c δ hδ u v _
    (GeometricAuxiliaryIntrinsicScalarEnergy.second_integrable G c δ hδ u v hT orbitU orbitV k t ht)
  exact (Finset.sum_congr rfl (fun a _ => second_patch_match G c δ hδ u v hT orbitU orbitV k a t ht)).trans h.symm

theorem firstTime_zero (k : Bool) {t : ℝ} (ht : t∉Ioc 0 T) : firstTime G c δ hδ u v hT orbitU orbitV k t=0 := by
  apply Finset.sum_eq_zero
  intro a _
  exact nativeFirstEnergy_zero _ _ _ _ _ _ _ ht
theorem secondTime_zero (k : Bool) {t : ℝ} (ht : t∉Ioc 0 T) : secondTime G c δ hδ u v hT orbitU orbitV k t=0 := by
  apply Finset.sum_eq_zero
  intro a _
  exact nativeSecondEnergy_zero _ _ _ _ _ _ _ ht

def globalFirstEnergy (k : Bool) (t : ℝ) : ℝ :=
  if ht : t∈Ioc 0 T then GeometricAuxiliaryIntrinsicScalarEnergy.firstEnergy G c δ hδ u v hT orbitU orbitV k
    ⟨t,ht.1.le,ht.2⟩ ht.1 else 0
def globalSecondEnergy (k : Bool) (t : ℝ) : ℝ :=
  if ht : t∈Ioc 0 T then GeometricAuxiliaryIntrinsicScalarEnergy.secondEnergy G c δ hδ u v hT orbitU orbitV k
    ⟨t,ht.1.le,ht.2⟩ ht.1 else 0

theorem firstTime_eq_globalFirstEnergy (k : Bool) :
    firstTime G c δ hδ u v hT orbitU orbitV k=globalFirstEnergy G c δ hδ u v hT orbitU orbitV k := by
  funext t
  by_cases ht : t∈Ioc 0 T
  · rw [globalFirstEnergy,dite_eq_left ht]
    exact firstTime_at G c δ hδ u v hT orbitU orbitV k ⟨t,ht.1.le,ht.2⟩ ht.1
  · rw [globalFirstEnergy,dite_eq_right ht,firstTime_zero G c δ hδ u v hT orbitU orbitV k ht]

theorem secondTime_eq_globalSecondEnergy (k : Bool) :
    secondTime G c δ hδ u v hT orbitU orbitV k=globalSecondEnergy G c δ hδ u v hT orbitU orbitV k := by
  funext t
  by_cases ht : t∈Ioc 0 T
  · rw [globalSecondEnergy,dite_eq_left ht]
    exact secondTime_at G c δ hδ u v hT orbitU orbitV k ⟨t,ht.1.le,ht.2⟩ ht.1
  · rw [globalSecondEnergy,dite_eq_right ht,secondTime_zero G c δ hδ u v hT orbitU orbitV k ht]

theorem globalFirstEnergy_stronglyMeasurable (k : Bool) : StronglyMeasurable (globalFirstEnergy G c δ hδ u v hT orbitU orbitV k) := by
  rw [←firstTime_eq_globalFirstEnergy]
  exact firstTime_stronglyMeasurable G c δ hδ u v hT orbitU orbitV k
theorem globalSecondEnergy_stronglyMeasurable (k : Bool) : StronglyMeasurable (globalSecondEnergy G c δ hδ u v hT orbitU orbitV k) := by
  rw [←secondTime_eq_globalSecondEnergy]
  exact secondTime_stronglyMeasurable G c δ hδ u v hT orbitU orbitV k

theorem globalEnergy_nonneg (k : Bool) (t : ℝ) : 0≤globalFirstEnergy G c δ hδ u v hT orbitU orbitV k t ∧
    0≤globalSecondEnergy G c δ hδ u v hT orbitU orbitV k t := by
  by_cases ht : t∈Ioc 0 T
  · simp only [globalFirstEnergy,globalSecondEnergy,dite_eq_left ht]
    exact GeometricAuxiliaryIntrinsicScalarEnergy.energy_nonneg G c δ hδ u v hT orbitU orbitV k ⟨t,ht.1.le,ht.2⟩ ht.1
  · simp only [globalFirstEnergy,globalSecondEnergy,dite_eq_right ht,le_refl,and_self]

end Auxiliary

end
end YangMillsUniqueness.Geometry.GeometricAuxiliaryIntrinsicScalarTime
