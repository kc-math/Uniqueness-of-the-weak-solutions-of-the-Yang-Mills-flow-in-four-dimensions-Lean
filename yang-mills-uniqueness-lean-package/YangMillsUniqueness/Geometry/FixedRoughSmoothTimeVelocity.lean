import YangMillsUniqueness.Geometry.LocalSmoothOrbitTemporalSource
import YangMillsUniqueness.Geometry.JointSmoothCurvatureTimeVariation
import YangMillsUniqueness.Analysis.BochnerPrimitiveDerivative
import YangMillsUniqueness.Analysis.RestrictedWeakTimePrimitive
import YangMillsUniqueness.Analysis.ContinuousBallLp
import YangMillsUniqueness.Spatial.OpenBallRestriction
import Mathlib.Analysis.Calculus.MeanValue

namespace YangMillsUniqueness.CompactLpTimeDerivative
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter WeakCoulombAlignment
open scoped Topology ENNReal ContDiff
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem hasDerivAt (U K : Set Domain) (hU : MeasurableSet U) (hKcompact : IsCompact K)
    (hUK : U⊆K) [IsFiniteMeasure (domainMeasure U)] (f g : ℝ → Domain → V)
    (q : ℝ → Lp V 2 (domainMeasure U)) (v : Lp V 2 (domainMeasure U))
    {J : Set ℝ} {t : ℝ} (hJ : J∈𝓝 t)
    (hq : ∀ s∈J,q s =ᵐ[domainMeasure U] f s)
    (hv : v =ᵐ[domainMeasure U] g t)
    (hf : ∀ s∈J,∀ x∈K,HasDerivAt (fun τ => f τ x) (g s x) s)
    (hg : ∀ x∈K,ContinuousAt (fun z : ℝ×Domain => g z.1 z.2) (t,x)) :
    HasDerivAt q v t := by
  let μ := domainMeasure U
  let Cμ : ℝ := (measureUnivNNReal μ : ℝ)^((2 : ℝ≥0∞).toReal)⁻¹
  have hK : 0≤Cμ := Real.rpow_nonneg (by positivity) _
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let δ := ε/(Cμ+1)
  have hδ : 0<δ := div_pos hε (by positivity)
  have hKd : Cμ*δ≤ε := by
    have he : δ*(Cμ+1)=ε := div_mul_cancel₀ ε (show Cμ+1≠0 by positivity)
    nlinarith only [he,hδ]
  have he : ∀ᶠ s in 𝓝 t,∀ x∈K,‖g s x-g t x‖<δ := by
    apply hKcompact.eventually_forall_of_forall_eventually
    intro x hx
    have hs : ContinuousAt (fun z : ℝ×Domain => g t z.2) (t,x) :=
      (hg x hx).comp (x := (t,x)) (f := fun z : ℝ×Domain => (t,z.2))
        ((continuous_const.prodMk continuous_snd).continuousAt)
    have hc := ((hg x hx).sub hs).norm
    exact hc.eventually (by simpa only [Pi.sub_apply,sub_self,norm_zero] using gt_mem_nhds hδ)
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp (he.and hJ)
  filter_upwards [Metric.ball_mem_nhds t hρ] with s hs
  have hpoint (x : Domain) (hx : x∈K) :
      ‖f s x-f t x-(s-t) • g t x‖≤δ*‖s-t‖ := by
    let R : ℝ → V := fun τ => f τ x-(τ-t) • g t x
    have hR (τ : ℝ) (hτ : τ∈ball t ρ) : HasDerivAt R (g τ x-g t x) τ := by
      simpa only [R,Pi.sub_def,id_eq,one_smul] using
        (hf τ (hball hτ).2 x hx).sub (((hasDerivAt_id τ).sub_const t).smul_const (g t x))
    have hh := (convex_ball t ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ => (hR τ hτ).hasDerivWithinAt)
      (fun τ hτ => ((hball hτ).1 x hx).le) (mem_ball_self hρ) hs
    have hval : R s-R t=f s x-f t x-(s-t) • g t x := by
      dsimp only [R]
      simp only [sub_self,zero_smul,sub_zero]
      abel
    rwa [hval] at hh
  have hb : ‖q s-q t-(s-t) • v‖≤Cμ*(δ*‖s-t‖) := by
    apply Lp.norm_le_of_ae_bound (mul_nonneg hδ.le (norm_nonneg _))
    filter_upwards [hq s (hball hs).2,hq t (mem_of_mem_nhds hJ),hv,
      Lp.coeFn_sub (q s-q t) ((s-t) • v),Lp.coeFn_sub (q s) (q t),Lp.coeFn_smul (s-t) v,
      ae_restrict_mem hU] with x hqs hqt hvx hsub hdiff hsm hx
    simp only [Pi.sub_apply] at hsub hdiff
    simp only [Pi.smul_apply] at hsm
    rw [hsub,hdiff,hsm,hqs,hqt,hvx]
    exact hpoint x (hUK hx)
  exact hb.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hKd (norm_nonneg (s-t)))

end
end YangMillsUniqueness.CompactLpTimeDerivative

namespace YangMillsUniqueness.WeakTimeStrongDerivative
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem ae_hasDerivAt {T : ℝ} (hT : 0<T) {A v : ℝ → H}
    (hA : ContinuousOn A (Icc 0 T)) (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hw : Model.HasWeakTimeDerivative A v T) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),HasDerivAt A (v t) t := by
  have hp := WeakTimeDerivativePrimitive.primitive hT hA (RestrictedWeakTimePrimitive.velocity hv)
    (RestrictedWeakTimePrimitive.weak_derivative hv hw)
  have hd := BochnerPrimitiveDerivative.ae_hasDerivAt_of_primitive (RestrictedWeakTimePrimitive.velocity hv) hp
  have he := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self : Ioo (0 : ℝ) T⊆Icc 0 T)
    (RestrictedWeakTimePrimitive.velocity_ae hv)
  filter_upwards [hd,he] with t ht he
  rwa [he] at ht

end
end YangMillsUniqueness.WeakTimeStrongDerivative

namespace YangMillsUniqueness.PositiveTimeExtension
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {H : Type*} [Zero H] {T : ℝ}

def value (f : (t : ℝ) → t∈Ioo 0 T → H) (t : ℝ) : H :=
  if ht : t∈Ioo 0 T then f t ht else 0

theorem ae_eq (f : (t : ℝ) → t∈Ioo 0 T → H) (v : ℝ → H)
    (hv : ∀ᵐ t ∂volume.restrict (Ioo 0 T),∀ ht : t∈Ioo 0 T,f t ht=v t) :
    value f =ᵐ[volume.restrict (Icc 0 T)] v := by
  have he : value f =ᵐ[volume.restrict (Ioo 0 T)] v := by
    filter_upwards [hv,ae_restrict_mem measurableSet_Ioo] with t hv ht
    rw [value,dite_eq_left ht]
    exact hv ht
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at he

end
end YangMillsUniqueness.PositiveTimeExtension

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

def field (z : ℝ×Domain) : CoefficientFiber rank := SmoothConnectionGauge.valueField (B z.1) z.2

include hB in
theorem field_joint : ContDiffOn ℝ (⊤ : ℕ∞) (field B) (Ioo 0 T×ˢV) := by
  have hp : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain => fun i : Fin 4 => B z.1 z.2 i) (Ioo 0 T×ˢV) :=
    contDiffOn_pi.mpr hB
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => MatrixFiber rank)).symm.toContinuousLinearMap.contDiff).comp_contDiffOn hp

def velocityField (t : ℝ) (x : Domain) : CoefficientFiber rank := fderiv ℝ (field B) (t,x) (1,0)

include hV hB in
theorem velocity_continuousAt {t : ℝ} (ht : t∈Ioo 0 T) {x : Domain} (hx : x∈V) :
    ContinuousAt (fun z : ℝ×Domain => velocityField B z.1 z.2) (t,x) := by
  have hd := (field_joint B hB).contDiffAt ((isOpen_Ioo.prod hV).mem_nhds (show (t,x)∈Ioo 0 T×ˢV from ⟨ht,hx⟩))
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (field B)) (t,x) := hd.fderiv_right (by simp)
  exact (hf.clm_apply contDiffAt_const).continuousAt

include hV hB in
theorem field_hasDerivAt {t : ℝ} (ht : t∈Ioo 0 T) {x : Domain} (hx : x∈V) :
    HasDerivAt (fun τ => field B (τ,x)) (velocityField B t x) t := by
  have hd := ((field_joint B hB).contDiffAt ((isOpen_Ioo.prod hV).mem_nhds (show (t,x)∈Ioo 0 T×ˢV from ⟨ht,hx⟩))).differentiableAt (by simp)
  exact hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

include hV hB in
theorem velocityField_apply {t : ℝ} (ht : t∈Ioo 0 T) {x : Domain} (hx : x∈V) (j : Fin 4) :
    velocityField B t x j=deriv (fun τ => B τ x j) t := by
  have hd : HasDerivAt (fun τ => B τ x j) (velocityField B t x j) t :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j).hasFDerivAt.comp_hasDerivAt t
      (field_hasDerivAt hV B hB ht hx)
  exact hd.deriv.symm

include hB in
theorem spatial_smooth {t : ℝ} (ht : t∈Ioo 0 T) (i : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => B t x i) V :=
  (hB i).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx => ⟨ht,hx⟩)

variable {U K : Set Domain} (hU : MeasurableSet U) [IsFiniteMeasure (domainMeasure U)]
  (hK : IsCompact K) (hUK : U⊆K) (hKV : K⊆V)

include hV hB hU hK hUK hKV in
theorem velocity_memLp {t : ℝ} (ht : t∈Ioo 0 T) :
    MemLp (velocityField B t) 2 (domainMeasure U) := by
  have hc : ContinuousOn (velocityField B t) K := by
    intro x hx
    exact ((velocity_continuousAt hV B hB ht (hKV hx)).comp
      (f := fun y : Domain => (t,y)) (x := x) (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc
  letI : IsFiniteMeasure ((volume : Measure Domain).restrict U) :=
    show IsFiniteMeasure (domainMeasure U) from inferInstance
  apply MemLp.of_bound ((hc.mono hUK).aestronglyMeasurable hU) C
  filter_upwards [ae_restrict_mem hU] with x hx
  exact hC x (hUK hx)

def velocityClass {t : ℝ} (ht : t∈Ioo 0 T) : Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  (velocity_memLp hV B hB hU hK hUK hKV ht).toLp (velocityField B t)

theorem velocityClass_ae {t : ℝ} (ht : t∈Ioo 0 T) :
    velocityClass hV B hB hU hK hUK hKV ht =ᵐ[domainMeasure U] velocityField B t :=
  MemLp.coeFn_toLp _

end
end YangMillsUniqueness.Geometry.JointSmoothSourceVelocity

namespace YangMillsUniqueness.Geometry.FixedRoughSmoothTimeVelocity
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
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
  (hImage : ∀ t∈Ioo 0 T,MetricRoughGaugeLocalEquation.localConnection G c i S D hG
    (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)) =ᵐ[domainMeasure (CompactBundleCover.patches i).U]
      SmoothConnectionGauge.valueField (B t))
local notation "s" => CompactBundleCover.patches i
local notation "A" => (fun t => MetricRoughGaugeLocalEquation.localConnection G c i S D hG
  (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)))
local notation "W" => (fun t => RoughFrameTimeRealization.linear G c i S hG (u.velocity t))

def smoothVelocity {t : ℝ} (ht : t∈Ioo 0 T) : Lp (CoefficientFiber rank) 2 (domainMeasure (s).U) :=
  JointSmoothSourceVelocity.velocityClass hV B hB (s).open_patch.measurableSet (s).compact (s).patch_compact hKV ht

include hImage in
theorem smooth_hasDerivAt {t : ℝ} (ht : t∈Ioo 0 T) :
    HasDerivAt A (smoothVelocity G c i hV hKV B hB ht) t :=
  CompactLpTimeDerivative.hasDerivAt (s).U (s).K (s).open_patch.measurableSet (s).compact (s).patch_compact
    (fun τ x => JointSmoothSourceVelocity.field B (τ,x)) (JointSmoothSourceVelocity.velocityField B)
    A (smoothVelocity G c i hV hKV B hB ht) (isOpen_Ioo.mem_nhds ht) hImage
    (JointSmoothSourceVelocity.velocityClass_ae hV B hB (s).open_patch.measurableSet (s).compact (s).patch_compact hKV ht)
    (fun _τ hτ _x hx => JointSmoothSourceVelocity.field_hasDerivAt hV B hB hτ (hKV hx))
    (fun _x hx => JointSmoothSourceVelocity.velocity_continuousAt hV B hB ht (hKV hx))

include hImage in
theorem ae_velocity_eq (hT : 0<T) : ∀ᵐ t ∂volume.restrict (Ioo 0 T),∀ ht : t∈Ioo 0 T,
    smoothVelocity G c i hV hKV B hB ht=W t := by
  have hd := TemporalSolutionRoughFrameData.time_data G c i S D hG u hT.le
  have hw := WeakTimeStrongDerivative.ae_hasDerivAt hT hd.1 hd.2.1 hd.2.2
  filter_upwards [hw] with t ht
  intro hpos
  exact (smooth_hasDerivAt G c i S D hG u hV hKV B hB hImage hpos).unique ht


omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem smoothVelocity_ae {t : ℝ} (ht : t∈Ioo 0 T) :
    smoothVelocity G c i hV hKV B hB ht =ᵐ[domainMeasure (s).U]
      JointSmoothSourceVelocity.velocityField B t :=
  JointSmoothSourceVelocity.velocityClass_ae hV B hB (s).open_patch.measurableSet (s).compact (s).patch_compact hKV ht

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem smoothVelocity_deriv_ae {t : ℝ} (ht : t∈Ioo 0 T) (j : Fin 4) :
    (fun x => smoothVelocity G c i hV hKV B hB ht x j) =ᵐ[domainMeasure (s).U]
      fun x => deriv (fun τ => B τ x j) t := by
  filter_upwards [smoothVelocity_ae G c i hV hKV B hB ht,ae_restrict_mem (s).open_patch.measurableSet] with x hv hx
  rw [hv]
  exact JointSmoothSourceVelocity.velocityField_apply hV B hB ht (hKV ((s).patch_compact hx)) j

include hImage in
theorem ae_velocity_eq_on_strip (hT : 0<T) {a b : ℝ} (ha : 0<a) (hb : b<T) :
    ∀ᵐ t ∂volume.restrict (Icc a b),∀ ht : t∈Ioo 0 T,
      smoothVelocity G c i hV hKV B hB ht=W t := by
  have hs : Icc a b⊆Ioo (0 : ℝ) T := fun _ ht => ⟨lt_of_lt_of_le ha ht.1,lt_of_le_of_lt ht.2 hb⟩
  exact ae_restrict_of_ae_restrict_of_subset hs
    (ae_velocity_eq G c i S D hG u hV hKV B hB hImage hT)

include hImage in
theorem ae_ball_velocity_eq (hT : 0<T) {b : Domain} {r : ℝ} (hBU : ball b r⊆(s).U) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),∀ ht : t∈Ioo 0 T,
      OpenBallRestriction.map hBU 2 (smoothVelocity G c i hV hKV B hB ht)=
        OpenBallRestriction.map hBU 2 (W t) := by
  filter_upwards [ae_velocity_eq G c i S D hG u hV hKV B hB hImage hT] with t hv
  intro ht
  exact congrArg (OpenBallRestriction.map hBU 2) (hv ht)


def extendedSmoothVelocity (t : ℝ) : Lp (CoefficientFiber rank) 2 (domainMeasure (s).U) :=
  PositiveTimeExtension.value (fun _t ht => smoothVelocity G c i hV hKV B hB ht) t

include hImage in
theorem extendedSmoothVelocity_ae (hT : 0<T) :
    extendedSmoothVelocity G c i hV hKV B hB =ᵐ[volume.restrict (Icc 0 T)] W := by
  exact PositiveTimeExtension.ae_eq (fun _t ht => smoothVelocity G c i hV hKV B hB ht) W
    (ae_velocity_eq G c i S D hG u hV hKV B hB hImage hT)

include hImage in
theorem extendedSmoothVelocity_memLp (hT : 0<T) :
    MemLp (extendedSmoothVelocity G c i hV hKV B hB) 2 (volume.restrict (Icc 0 T)) :=
  (TemporalSolutionRoughFrameData.time_data G c i S D hG u hT.le).2.1.ae_eq
    (extendedSmoothVelocity_ae G c i S D hG u hV hKV B hB hImage hT).symm

def velocityTime (hT : 0<T) :
    Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (s).U)) 2 (volume.restrict (Icc 0 T)) :=
  (extendedSmoothVelocity_memLp G c i S D hG u hV hKV B hB hImage hT).toLp
    (extendedSmoothVelocity G c i hV hKV B hB)

theorem velocityTime_ae (hT : 0<T) :
    velocityTime G c i S D hG u hV hKV B hB hImage hT =ᵐ[volume.restrict (Icc 0 T)] W :=
  (MemLp.coeFn_toLp _).trans (extendedSmoothVelocity_ae G c i S D hG u hV hKV B hB hImage hT)

end
end YangMillsUniqueness.Geometry.FixedRoughSmoothTimeVelocity
