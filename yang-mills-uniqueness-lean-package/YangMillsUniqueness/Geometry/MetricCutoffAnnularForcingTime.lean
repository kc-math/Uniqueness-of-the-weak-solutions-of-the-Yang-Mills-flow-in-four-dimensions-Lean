import YangMillsUniqueness.Geometry.MetricOneFormAnnularYoung
import YangMillsUniqueness.Geometry.JointSmoothMetricCutoffVelocityEnergy

/-! The literal annular coordinate forcing is the squared L2 norm of
actual cutoff-derivative multipliers of the same native source velocity. -/
namespace YangMillsUniqueness.Geometry.MetricCutoffAnnularForcingTime
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric Filter Gauge
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  {p : M} (s : IntrinsicMetricPatch.Patch p) (φ : Domain → ℝ)
  (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)

/-- These are constructed from the actual differential of the fixed cutoff. -/
def derivativeMultiplier (n : Fin 4) :
    Lp (CoefficientFiber rank) 2 (domainMeasure s.U) →L[ℝ]
      Lp (CoefficientFiber rank) 2 (domainMeasure s.U) :=
  CompactScalarGradient.multiply s.window (fun x => testDerivative φ x n)
    (((hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous.continuousOn) 2

def derivativeBound (n : Fin 4) : ℝ :=
  CompactScalarGradient.bound (V := CoefficientFiber rank) s.window (fun x => testDerivative φ x n)

def forcingBound : ℝ := ∑ n : Fin 4,(derivativeBound (rank := rank) s φ n)^2

theorem forcingBound_nonneg : 0≤forcingBound (rank := rank) s φ :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

def nativeForcing (q : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) : ℝ :=
  ∑ n : Fin 4,‖derivativeMultiplier s φ hφ n q‖^2

theorem nativeForcing_nonneg (q : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) :
    0≤nativeForcing s φ hφ q := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem nativeForcing_le (q : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) :
    nativeForcing s φ hφ q≤forcingBound (rank := rank) s φ*‖q‖^2 := by
  rw [nativeForcing,forcingBound,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n _
  have hb := CompactScalarGradient.norm_multiply_le s.window
    (fun x => testDerivative φ x n)
    (((hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous.continuousOn) 2 q
  calc
    _ ≤ (derivativeBound (rank := rank) s φ n*‖q‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = _ := mul_pow _ _ _

theorem derivativeMultiplier_ae (q : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) (n : Fin 4) :
    derivativeMultiplier s φ hφ n q =ᵐ[domainMeasure s.U] fun x => testDerivative φ x n • q x :=
  CompactScalarGradient.multiply_ae s.window (fun x => testDerivative φ x n)
    (((hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous.continuousOn) 2 q

theorem square_integrable (q : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) (n : Fin 4) :
    Integrable (fun x => ‖derivativeMultiplier s φ hφ n q x‖^2) (domainMeasure s.U) :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)

theorem coordinateIntegrand_ae (q : Lp (CoefficientFiber rank) 2 (domainMeasure s.U))
    (P : Domain → Fin 4 → MatrixFiber rank)
    (hq : q =ᵐ[domainMeasure s.U] fun x => WithLp.toLp 2 (P x)) :
    (fun x => ∑ n : Fin 4,‖derivativeMultiplier s φ hφ n q x‖^2) =ᵐ[domainMeasure s.U]
      MetricOneFormAnnularYoung.coordinateError φ P := by
  filter_upwards [ae_all_iff.mpr (fun n : Fin 4 => derivativeMultiplier_ae s φ hφ q n),hq] with x hm hx
  simp only [hm,hx,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,PiLp.norm_sq_eq_of_L2,
    PiLp.toLp_apply,MetricOneFormAnnularYoung.coordinateError,Finset.sum_mul]

include hφ in
/-- The coordinate error is integrable from genuine L2 representatives;
no smoothness or integrability of the raw represented one-form is assumed. -/
theorem coordinateIntegrable_restrict (q : Lp (CoefficientFiber rank) 2 (domainMeasure s.U))
    (P : Domain → Fin 4 → MatrixFiber rank)
    (hq : q =ᵐ[domainMeasure s.U] fun x => WithLp.toLp 2 (P x)) :
    Integrable (MetricOneFormAnnularYoung.coordinateError φ P) (domainMeasure s.U) :=
  (integrable_finsetSum Finset.univ (fun n _ => square_integrable s φ hφ q n)).congr
    (coordinateIntegrand_ae s φ hφ q P hq)

theorem coordinateError_zero_off (hφU : tsupport φ⊆s.U)
    (P : Domain → Fin 4 → MatrixFiber rank) {x : Domain} (hx : x∉s.U) :
    MetricOneFormAnnularYoung.coordinateError φ P x=0 := by
  have hn : x∉tsupport φ := fun h => hx (hφU h)
  have hd (n : Fin 4) : testDerivative φ x n=0 := by
    rw [testDerivative,fderiv_of_notMem_tsupport ℝ hn]
    rfl
  simp only [MetricOneFormAnnularYoung.coordinateError,hd,zero_pow (by norm_num : 2≠0),
    Finset.sum_const_zero,zero_mul]

include hφ in
theorem coordinateIntegrable (hφU : tsupport φ⊆s.U)
    (q : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) (P : Domain → Fin 4 → MatrixFiber rank)
    (hq : q =ᵐ[domainMeasure s.U] fun x => WithLp.toLp 2 (P x)) :
    Integrable (MetricOneFormAnnularYoung.coordinateError φ P) volume := by
  have hi : IntegrableOn (MetricOneFormAnnularYoung.coordinateError φ P) s.U volume :=
    coordinateIntegrable_restrict s φ hφ q P hq
  exact hi.integrable_of_forall_notMem_eq_zero (fun x hx => coordinateError_zero_off s φ hφU P hx)

theorem coordinateIntegral_eq_native (hφU : tsupport φ⊆s.U)
    (q : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) (P : Domain → Fin 4 → MatrixFiber rank)
    (hq : q =ᵐ[domainMeasure s.U] fun x => WithLp.toLp 2 (P x)) :
    (∫ x,MetricOneFormAnnularYoung.coordinateError φ P x)=nativeForcing s φ hφ q := by
  symm
  calc
    _ = ∑ n : Fin 4,∫ x,‖derivativeMultiplier s φ hφ n q x‖^2 ∂domainMeasure s.U :=
      Finset.sum_congr rfl (fun _ _ => HilbertArrayLp.norm_sq_eq_integral _ _)
    _ = ∫ x,∑ n : Fin 4,‖derivativeMultiplier s φ hφ n q x‖^2 ∂domainMeasure s.U :=
      (integral_finsetSum _ (fun n _ => square_integrable s φ hφ q n)).symm
    _ = ∫ x,MetricOneFormAnnularYoung.coordinateError φ P x ∂domainMeasure s.U :=
      integral_congr_ae (coordinateIntegrand_ae s φ hφ q P hq)
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => coordinateError_zero_off s φ hφU P hx)

include hφ in
theorem coordinateIntegral_le (hφU : tsupport φ⊆s.U)
    (q : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) (P : Domain → Fin 4 → MatrixFiber rank)
    (hq : q =ᵐ[domainMeasure s.U] fun x => WithLp.toLp 2 (P x)) :
    (∫ x,MetricOneFormAnnularYoung.coordinateError φ P x)≤forcingBound (rank := rank) s φ*‖q‖^2 := by
  rw [coordinateIntegral_eq_native s φ hφ hφU q P hq]
  exact nativeForcing_le s φ hφ q

/-- Every bounded cutoff-derivative multiplier acts on the same native
L2 time class, so the finite sum of its squared norms is genuinely L1. -/
theorem nativeForcing_integrable {ν : Measure ℝ}
    (q : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) (hq : MemLp q 2 ν) :
    Integrable (fun t => nativeForcing s φ hφ (q t)) ν := by
  apply integrable_finsetSum Finset.univ
  intro n _
  have hm := (derivativeMultiplier s φ hφ n).comp_memLp' hq
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm

theorem nativeForcing_integral_le {ν : Measure ℝ}
    (q : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) (hq : MemLp q 2 ν) :
    (∫ t,nativeForcing s φ hφ (q t) ∂ν)≤forcingBound (rank := rank) s φ*(∫ t,‖q t‖^2 ∂ν) := by
  have hn := (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq
  calc
    _ ≤ ∫ t,forcingBound (rank := rank) s φ*‖q t‖^2 ∂ν :=
      integral_mono (nativeForcing_integrable s φ hφ q hq) (hn.const_mul _)
        (fun t => nativeForcing_le s φ hφ (q t))
    _ = _ := integral_const_mul _ _

theorem forcingBound_subdomain_eq {W : Set Domain} (hW : IsOpen W) (hWS : W⊆s.U) :
    forcingBound (rank := rank) (MetricPatchSubdomain.patch s hW hWS) φ=
      forcingBound (rank := rank) s φ := rfl

end
end YangMillsUniqueness.Geometry.MetricCutoffAnnularForcingTime

namespace YangMillsUniqueness.Geometry.FixedRoughSmoothAnnularForcingTime
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric Filter Gauge
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open MetricCutoffAnnularForcingTime JointSmoothCurvatureTimeVariation
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

/-- This is literally the coordinate error used by the actual energy inequality. -/
def forcing (φ : Domain → ℝ) (B : ℝ → MatrixConnection rank) (t : ℝ) : ℝ :=
  ∫ x,MetricOneFormAnnularYoung.coordinateError φ (velocity B t) x

theorem forcing_nonneg (φ : Domain → ℝ) (B : ℝ → MatrixConnection rank) (t : ℝ) :
    0≤forcing φ B t := integral_nonneg (fun x => MetricOneFormAnnularYoung.coordinateError_nonneg φ (velocity B t) x)

section SourcePath
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  {p : M} (s : IntrinsicMetricPatch.Patch p) {T : ℝ} {V : Set Domain} (hV : IsOpen V)
  (hKV : s.K⊆V) (B : ℝ → MatrixConnection rank)
  (hB : ∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain => B z.1 z.2 j) (Ioo 0 T×ˢV))

theorem sourcePath_ae {t : ℝ} (ht : t∈Ioo 0 T) :
    JointSmoothMetricVelocityEnergy.velocityPath hV B hB s hKV t =ᵐ[domainMeasure s.U]
      fun x => WithLp.toLp 2 (velocity B t x) := by
  filter_upwards [JointSmoothMetricVelocityEnergy.velocityPath_ae hV B hB s hKV ht,
    ae_restrict_mem s.open_patch.measurableSet] with x hq hx
  rw [hq]
  apply PiLp.ext
  intro j
  exact JointSmoothMetricVelocityEnergy.velocityField_component_eq hV B hB ht (hKV (s.patch_compact hx)) j

theorem forcing_eq_native (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφU : tsupport φ⊆s.U) {t : ℝ} (ht : t∈Ioo 0 T) :
    forcing φ B t=nativeForcing s φ hφ (JointSmoothMetricVelocityEnergy.velocityPath hV B hB s hKV t) :=
  coordinateIntegral_eq_native s φ hφ hφU _ (velocity B t) (sourcePath_ae s hV hKV B hB ht)

theorem forcing_le_native (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφU : tsupport φ⊆s.U) {t : ℝ} (ht : t∈Ioo 0 T) :
    forcing φ B t≤forcingBound (rank := rank) s φ*
      ‖JointSmoothMetricVelocityEnergy.velocityPath hV B hB s hKV t‖^2 := by
  rw [forcing_eq_native s hV hKV B hB φ hφ hφU ht]
  exact nativeForcing_le s φ hφ _

theorem forcing_ae_native (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφU : tsupport φ⊆s.U) :
    forcing φ B =ᵐ[volume.restrict (Icc 0 T)] fun t =>
      nativeForcing s φ hφ (JointSmoothMetricVelocityEnergy.velocityPath hV B hB s hKV t) := by
  have he : forcing φ B =ᵐ[volume.restrict (Ioo 0 T)] fun t =>
      nativeForcing s φ hφ (JointSmoothMetricVelocityEnergy.velocityPath hV B hB s hKV t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact forcing_eq_native s hV hKV B hB φ hφ hφU ht
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at he
end SourcePath

section ActualWeakFlow
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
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
    (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)) =ᵐ[
      domainMeasure (CompactBundleCover.patches i).U] SmoothConnectionGauge.valueField (B t))

include hV hKV hB hImage in
/-- The actual original weak-flow velocity supplies the genuine native
L2 time class. No extra time-integrability premise is introduced. -/
theorem forcing_integrable (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφU : tsupport φ⊆(CompactBundleCover.patches i).U) (hT : 0<T) :
    Integrable (forcing φ B) (volume.restrict (Icc 0 T)) := by
  have hq : MemLp (JointSmoothMetricVelocityEnergy.velocityPath hV B hB
      (CompactBundleCover.patches i) hKV) 2 (volume.restrict (Icc 0 T)) :=
    FixedRoughSmoothTimeVelocity.extendedSmoothVelocity_memLp G c i S D hG u hV hKV B hB hImage hT
  exact (nativeForcing_integrable (CompactBundleCover.patches i) φ hφ _ hq).congr
    (forcing_ae_native (CompactBundleCover.patches i) hV hKV B hB φ hφ hφU).symm

include hV hKV hB hImage in
theorem forcing_le_original_velocity_ae (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφU : tsupport φ⊆(CompactBundleCover.patches i).U) (hT : 0<T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),forcing φ B t≤
      forcingBound (rank := rank) (CompactBundleCover.patches i) φ*
        ‖RoughFrameTimeRealization.linear G c i S hG (u.velocity t)‖^2 := by
  have hp : JointSmoothMetricVelocityEnergy.velocityPath hV B hB (CompactBundleCover.patches i) hKV =ᵐ[
      volume.restrict (Icc 0 T)] fun t => RoughFrameTimeRealization.linear G c i S hG (u.velocity t) :=
    FixedRoughSmoothTimeVelocity.extendedSmoothVelocity_ae G c i S D hG u hV hKV B hB hImage hT
  filter_upwards [forcing_ae_native (CompactBundleCover.patches i) hV hKV B hB φ hφ hφU,hp] with t hf hq
  rw [hf,←hq]
  exact nativeForcing_le (CompactBundleCover.patches i) φ hφ _
include hV hKV hB hImage in
theorem forcing_integral_le_original_velocity (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφU : tsupport φ⊆(CompactBundleCover.patches i).U) (hT : 0<T) :
    (∫ t,forcing φ B t ∂volume.restrict (Icc 0 T))≤
      forcingBound (rank := rank) (CompactBundleCover.patches i) φ*
        (∫ t,‖RoughFrameTimeRealization.linear G c i S hG (u.velocity t)‖^2 ∂volume.restrict (Icc 0 T)) := by
  have hq := (TemporalSolutionRoughFrameData.time_data G c i S D hG u hT.le).2.1
  have hn := (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq
  calc
    _ ≤ ∫ t,forcingBound (rank := rank) (CompactBundleCover.patches i) φ*
        ‖RoughFrameTimeRealization.linear G c i S hG (u.velocity t)‖^2 ∂volume.restrict (Icc 0 T) :=
      integral_mono_ae (forcing_integrable G c i S D hG u hV hKV B hB hImage φ hφ hφU hT)
        (hn.const_mul _) (forcing_le_original_velocity_ae G c i S D hG u hV hKV B hB hImage φ hφ hφU hT)
    _ = _ := integral_const_mul _ _

end ActualWeakFlow
end
end YangMillsUniqueness.Geometry.FixedRoughSmoothAnnularForcingTime
