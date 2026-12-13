import YangMillsUniqueness.Geometry.FixedRoughSmoothTimeVelocity
import Mathlib.MeasureTheory.Measure.OpenPos

namespace YangMillsUniqueness.CompactLpFamilyContinuity
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter WeakCoulombAlignment
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem continuousAt (U K : Set Domain) (hU : MeasurableSet U) (hK : IsCompact K)
    (hUK : U⊆K) [IsFiniteMeasure (domainMeasure U)] (f : ℝ → Domain → E)
    (q : ℝ → Lp E 2 (domainMeasure U)) {J : Set ℝ} {t : ℝ} (hJ : J∈𝓝 t)
    (hq : ∀ τ∈J,q τ =ᵐ[domainMeasure U] f τ)
    (hf : ∀ x∈K,ContinuousAt (fun z : ℝ×Domain => f z.1 z.2) (t,x)) :
    ContinuousAt q t := by
  let Cμ : ℝ := (measureUnivNNReal (domainMeasure U) : ℝ)^((2 : ℝ≥0∞).toReal)⁻¹
  have hC : 0≤Cμ := Real.rpow_nonneg (by positivity) _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(Cμ+1)
  have hδ : 0<δ := div_pos hε (by positivity)
  have hCd : Cμ*δ<ε := by
    have he : δ*(Cμ+1)=ε := div_mul_cancel₀ ε (show Cμ+1≠0 by positivity)
    nlinarith only [he,hδ]
  have he : ∀ᶠ τ in 𝓝 t,∀ x∈K,‖f τ x-f t x‖<δ := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have hs : ContinuousAt (fun z : ℝ×Domain => f t z.2) (t,x) :=
      (hf x hx).comp (x := (t,x)) (f := fun z : ℝ×Domain => (t,z.2))
        ((continuous_const.prodMk continuous_snd).continuousAt)
    exact ((hf x hx).sub hs).norm.eventually
      (by simpa only [Pi.sub_apply,sub_self,norm_zero] using gt_mem_nhds hδ)
  filter_upwards [he,hJ] with τ he hτ
  have hn : ‖q τ-q t‖≤Cμ*δ := by
    apply Lp.norm_le_of_ae_bound hδ.le
    filter_upwards [Lp.coeFn_sub (q τ) (q t),hq τ hτ,hq t (mem_of_mem_nhds hJ),
      ae_restrict_mem hU] with x hs hτx htx hx
    simp only [Pi.sub_apply] at hs
    rw [hs,hτx,htx]
    exact (he x (hUK hx)).le
  exact (by simpa only [dist_eq_norm] using hn.trans_lt hCd)

end
end YangMillsUniqueness.CompactLpFamilyContinuity

namespace YangMillsUniqueness.Geometry.JointSmoothSourceVelocity
noncomputable section
open MeasureTheory Spatial Set Metric Filter Gauge WeakCoulombAlignment
open scoped Topology ENNReal ContDiff
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {T : ℝ} {V : Set Domain} (hV : IsOpen V)
  (B : ℝ → MatrixConnection rank)
  (hB : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain => B z.1 z.2 i) (Ioo 0 T×ˢV))
  {U K : Set Domain} (hU : MeasurableSet U) [IsFiniteMeasure (domainMeasure U)]
  (hK : IsCompact K) (hUK : U⊆K) (hKV : K⊆V)

theorem extended_continuousOn : ContinuousOn
    (PositiveTimeExtension.value (fun _t ht => velocityClass hV B hB hU hK hUK hKV ht)) (Ioo 0 T) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  apply CompactLpFamilyContinuity.continuousAt U K hU hK hUK (velocityField B)
    (PositiveTimeExtension.value (fun _t ht => velocityClass hV B hB hU hK hUK hKV ht))
    (isOpen_Ioo.mem_nhds ht)
  · intro τ hτ
    rw [PositiveTimeExtension.value,dite_eq_left hτ]
    exact velocityClass_ae hV B hB hU hK hUK hKV hτ
  · intro x hx
    exact velocity_continuousAt hV B hB ht (hKV hx)

end
end YangMillsUniqueness.Geometry.JointSmoothSourceVelocity

namespace YangMillsUniqueness.Geometry.MetricSourcePairingContinuity
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric
open scoped Bundle Topology ENNReal ContDiff
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)

theorem one_continuousOn {J : Set ℝ}
    (v : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) (hv : ContinuousOn v J)
    (Q : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) :
    ContinuousOn (fun t => MetricPatchWeakPairing.onePair s (v t) Q) J := hv.inner continuousOn_const

theorem curvature_continuousOn {J : Set ℝ}
    (a : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure s.U))
    (F : ℝ → Lp (TensorFiber rank) 2 (domainMeasure s.U))
    (ha : ContinuousOn a J) (hF : ContinuousOn F J)
    (L : Lp (TensorFiber rank) 2 (domainMeasure s.U))
    (P : Lp (CoefficientFiber rank) ∞ (domainMeasure s.U)) :
    ContinuousOn (fun t => MetricPatchCovariantPairing.curvaturePair s (F t) L (a t) P) J := by
  have hc : ContinuousOn (fun t =>
      BoundedTestCovariantTensor.full (domainMeasure s.U) L (a t) P) J :=
    (continuousOn_const (c := BoundedTestCovariantTensor.exteriorLp (domainMeasure s.U) L)).add
      ((BoundedTestCovariantTensor.perturbation (domainMeasure s.U) P).continuous.comp_continuousOn ha)
  have hm := (MetricPatchWeakPairing.twoOperator s).continuous.comp_continuousOn hc
  exact (continuousOn_const (c := (1/2 : ℝ))).mul (hF.inner hm)

theorem continuousOn {J : Set ℝ}
    (v a : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure s.U))
    (F : ℝ → Lp (TensorFiber rank) 2 (domainMeasure s.U))
    (hv : ContinuousOn v J) (ha : ContinuousOn a J) (hF : ContinuousOn F J)
    (Q : Lp (CoefficientFiber rank) 2 (domainMeasure s.U))
    (L : Lp (TensorFiber rank) 2 (domainMeasure s.U))
    (P : Lp (CoefficientFiber rank) ∞ (domainMeasure s.U)) :
    ContinuousOn (fun t => MetricPatchWeakPairing.onePair s (v t) Q+
      MetricPatchCovariantPairing.curvaturePair s (F t) L (a t) P) J :=
  (one_continuousOn s v hv Q).add (curvature_continuousOn s a F ha hF L P)

end
end YangMillsUniqueness.Geometry.MetricSourcePairingContinuity

namespace YangMillsUniqueness.Geometry.FixedRoughSmoothSourceEquation
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric Filter Gauge
open WeakCoulombAlignment HilbertCurvature WeakExterior ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle Topology ENNReal ContDiff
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
  (i : Index G c)
  (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U,S x∈G.carrier)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {V : Set Domain} (hV : IsOpen V) (hKV : (CompactBundleCover.patches i).K⊆V)
  (B : ℝ → MatrixConnection rank)
  (hB : ∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain => B z.1 z.2 j) (Ioo 0 T×ˢV))
local notation "s" => CompactBundleCover.patches i
local notation "A" => (fun t => MetricRoughGaugeLocalEquation.localConnection G c i S D hG
  (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)))
local notation "F" => (fun t => MetricRoughGaugeLocalEquation.localCurvature G c i S hG
  (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t)))
local notation "Bt" => FixedRoughSmoothTimeVelocity.extendedSmoothVelocity G c i hV hKV B hB

def pairing (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (s).U))
    (L : Lp (TensorFiber rank) 2 (domainMeasure (s).U))
    (P : Lp (CoefficientFiber rank) ∞ (domainMeasure (s).U)) (t : ℝ) : ℝ :=
  MetricPatchWeakPairing.onePair s (Bt t) Q+MetricPatchCovariantPairing.curvaturePair s (F t) L (A t) P

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem velocity_continuousOn : ContinuousOn Bt (Ioo 0 T) :=
  JointSmoothSourceVelocity.extended_continuousOn hV B hB
    (s).open_patch.measurableSet (s).compact (s).patch_compact hKV

theorem connection_continuousOn : ContinuousOn A (Icc 0 T) :=
  RoughFrameTimeRealization.continuousOn_localConnection G c i S D hG u.connection_continuous

theorem curvature_continuousOn : ContinuousOn F (Icc 0 T) :=
  (FixedOrthogonalConjugationInverse.continuous_tensor S (hG.mono fun _ hx => G.orthogonal _ hx)).comp_continuousOn
    ((CocycleIntrinsicTwoFormL2Space.localValue G c i).continuous.comp_continuousOn u.curvature_continuous)

theorem pairing_continuousOn (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (s).U))
    (L : Lp (TensorFiber rank) 2 (domainMeasure (s).U))
    (P : Lp (CoefficientFiber rank) ∞ (domainMeasure (s).U)) :
    ContinuousOn (pairing G c i S D hG u hV hKV B hB Q L P) (Ioo 0 T) :=
  MetricSourcePairingContinuity.continuousOn s Bt A F
    (velocity_continuousOn G c i hV hKV B hB)
    ((connection_continuousOn G c i S D hG u).mono Ioo_subset_Icc_self)
    ((curvature_continuousOn G c i S hG u).mono Ioo_subset_Icc_self) Q L P

include hB in
theorem spatial_family : ∀ t∈Ioo 0 T,∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (fun x => B t x j) V :=
  fun _t ht j => JointSmoothSourceVelocity.spatial_smooth B hB ht j

variable (hw : WeakGradient (CompactBundleCover.patches i).U S D)
  (hLie : ∀ t∈Ioo 0 T,∀ x∈V,∀ j,B t x j∈G.lie)
  (hImage : ∀ t∈Ioo 0 T,MetricRoughGaugeLocalEquation.localConnection G c i S D hG
    (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)) =ᵐ[
      domainMeasure (CompactBundleCover.patches i).U] SmoothConnectionGauge.valueField (B t))

set_option linter.defProp false in
include hV hKV hB hw hLie in
def sourceBuilder (hT : 0<T) :=
  LocalSmoothOrbitTemporalSource.exists_ae_velocity_source
    G c u hT.le i S D hw hG hV hKV B (spatial_family B hB) hLie

include hV hKV hB hw hLie hImage in
theorem exists_ae_source (hT : 0<T)
    (f : Domain → CoefficientFiber rank) (hf : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (fun x => f x j))
    (hc : HasCompactSupport f) (hs : tsupport f⊆(s).U) (hl : ∀ x j,f x j∈G.lie) :
    ∃ (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (s).U))
      (L : Lp (TensorFiber rank) 2 (domainMeasure (s).U))
      (P : Lp (CoefficientFiber rank) ∞ (domainMeasure (s).U)),
      (Q =ᵐ[domainMeasure (s).U] f) ∧ (P =ᵐ[domainMeasure (s).U] f) ∧
      (L =ᵐ[domainMeasure (s).U] fun x => WithLp.toLp 2 (fun j : Fin 4 =>
        WithLp.toLp 2 (fun k : Fin 4 => fderiv ℝ (fun y => f y j) x (EuclideanSpace.single k 1)))) ∧
      (∀ t∈Ioo 0 T,(F t =ᵐ[domainMeasure (s).U] SmoothConnectionGauge.curvatureField (B t)) ∧
        WeakCurvature (s).U (A t) (F t)) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),t∈Ioo 0 T →
        MetricPatchWeakPairing.onePair s (RoughFrameTimeRealization.linear G c i S hG (u.velocity t)) Q+
          MetricPatchCovariantPairing.curvaturePair s (F t) L (A t) P=0 := by
  exact sourceBuilder G c i S D hG u hV hKV B hB hw hLie hT hImage f hf hc hs hl

include hImage in
theorem actual_velocity_ae (hT : 0<T) : Bt =ᵐ[volume.restrict (Icc 0 T)]
    fun t => RoughFrameTimeRealization.linear G c i S hG (u.velocity t) :=
  FixedRoughSmoothTimeVelocity.extendedSmoothVelocity_ae G c i S D hG u hV hKV B hB hImage hT

def velocityPairing (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (s).U))
    (L : Lp (TensorFiber rank) 2 (domainMeasure (s).U))
    (P : Lp (CoefficientFiber rank) ∞ (domainMeasure (s).U)) (t : ℝ) : ℝ :=
  MetricPatchWeakPairing.onePair s (RoughFrameTimeRealization.linear G c i S hG (u.velocity t)) Q+
    MetricPatchCovariantPairing.curvaturePair s (F t) L (A t) P

include hImage in
private theorem pairing_eq_velocity_ae (hT : 0<T)
    (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (s).U))
    (L : Lp (TensorFiber rank) 2 (domainMeasure (s).U))
    (P : Lp (CoefficientFiber rank) ∞ (domainMeasure (s).U)) :
    pairing G c i S D hG u hV hKV B hB Q L P =ᵐ[volume.restrict (Ioo 0 T)]
      velocityPairing G c i S D hG u Q L P := by
  have he := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self : Ioo (0 : ℝ) T⊆Icc 0 T)
    (actual_velocity_ae G c i S D hG u hV hKV B hB hImage hT)
  filter_upwards [he] with t ht
  exact congrArg (fun H : Lp (CoefficientFiber rank) 2 (domainMeasure (s).U) =>
    MetricPatchWeakPairing.onePair s H Q+MetricPatchCovariantPairing.curvaturePair s (F t) L (A t) P) ht

include hImage in
private theorem pairing_ae_zero (hT : 0<T)
    (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (s).U))
    (L : Lp (TensorFiber rank) 2 (domainMeasure (s).U))
    (P : Lp (CoefficientFiber rank) ∞ (domainMeasure (s).U))
    (hEq : ∀ᵐ t ∂volume.restrict (Icc 0 T),t∈Ioo 0 T →
      velocityPairing G c i S D hG u Q L P t=0) :
    pairing G c i S D hG u hV hKV B hB Q L P =ᵐ[volume.restrict (Ioo 0 T)] fun _ => 0 := by
  have hEq' := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self : Ioo (0 : ℝ) T⊆Icc 0 T) hEq
  have he : velocityPairing G c i S D hG u Q L P =ᵐ[volume.restrict (Ioo 0 T)] fun _ => 0 := by
    filter_upwards [hEq',ae_restrict_mem measurableSet_Ioo] with t ht hpos
    exact ht hpos
  exact (pairing_eq_velocity_ae G c i S D hG u hV hKV B hB hImage hT Q L P).trans he

include hImage in
private theorem upgrade_pairing (hT : 0<T)
    (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (s).U))
    (L : Lp (TensorFiber rank) 2 (domainMeasure (s).U))
    (P : Lp (CoefficientFiber rank) ∞ (domainMeasure (s).U))
    (hEq : ∀ᵐ t ∂volume.restrict (Icc 0 T),t∈Ioo 0 T →
      MetricPatchWeakPairing.onePair s (RoughFrameTimeRealization.linear G c i S hG (u.velocity t)) Q+
        MetricPatchCovariantPairing.curvaturePair s (F t) L (A t) P=0) :
    ∀ t∈Ioo 0 T,pairing G c i S D hG u hV hKV B hB Q L P t=0 :=
  Measure.eqOn_open_of_ae_eq (pairing_ae_zero G c i S D hG u hV hKV B hB hImage hT Q L P hEq) isOpen_Ioo
    (pairing_continuousOn G c i S D hG u hV hKV B hB Q L P) continuousOn_const


include hw hLie hImage in
theorem exists_all_time_equation (hT : 0<T)
    (f : Domain → CoefficientFiber rank) (hf : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (fun x => f x j))
    (hc : HasCompactSupport f) (hs : tsupport f⊆(s).U) (hl : ∀ x j,f x j∈G.lie) :
    ∃ (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (s).U))
      (L : Lp (TensorFiber rank) 2 (domainMeasure (s).U))
      (P : Lp (CoefficientFiber rank) ∞ (domainMeasure (s).U)),
      (Q =ᵐ[domainMeasure (s).U] f) ∧ (P =ᵐ[domainMeasure (s).U] f) ∧
      (L =ᵐ[domainMeasure (s).U] fun x => WithLp.toLp 2 (fun j : Fin 4 =>
        WithLp.toLp 2 (fun k : Fin 4 => fderiv ℝ (fun y => f y j) x (EuclideanSpace.single k 1)))) ∧
      (∀ t∈Ioo 0 T,(F t =ᵐ[domainMeasure (s).U] SmoothConnectionGauge.curvatureField (B t)) ∧
        WeakCurvature (s).U (A t) (F t)) ∧
      ∀ t∈Ioo 0 T,pairing G c i S D hG u hV hKV B hB Q L P t=0 := by
  have hres := sourceBuilder G c i S D hG u hV hKV B hB hw hLie hT hImage f hf hc hs hl
  rcases hres with ⟨Q,L,P,hQ,hP,hL,hCurv,hEq⟩
  refine ⟨Q,L,P,hQ,hP,hL,hCurv,?_⟩
  exact upgrade_pairing G c i S D hG u hV hKV B hB hImage hT Q L P hEq

end
end YangMillsUniqueness.Geometry.FixedRoughSmoothSourceEquation
