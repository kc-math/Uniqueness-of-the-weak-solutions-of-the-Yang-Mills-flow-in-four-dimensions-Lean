import YangMillsUniqueness.Geometry.FixedRoughSmoothCutoffEnergyIdentity

/-! The SAME actual full metric velocity gradient has a genuine native
L2 path continuous at positive times. No terminal-time smoothness is assumed. -/
namespace YangMillsUniqueness.Geometry.JointSmoothMetricCutoffVelocityDissipation
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric Filter Gauge
open WeakCoulombAlignment ManifoldTangentMetric HilbertCurvature
open JointSmoothCurvatureTimeVariation MetricCurvatureNoether MetricOneFormWeitzenbock
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem oneDerivative_velocity_germ (A B : ℝ → MatrixConnection rank)
    {z : ℝ×Domain} (g : MetricChristoffelCurvature.MetricField)
    (h : ∀ i,(fun w : ℝ×Domain => A w.1 w.2 i) =ᶠ[𝓝 z] fun w => B w.1 w.2 i) (n j : Fin 4) :
    (fun w : ℝ×Domain => oneDerivative g (A w.1) (velocity A w.1) w.2 n j) =ᶠ[𝓝 z]
      fun w => oneDerivative g (B w.1) (velocity B w.1) w.2 n j := by
  filter_upwards [JointSmoothCurvatureTimeVariation.covariant_germ h (velocity_germ h j) n,
    Filter.eventually_all.mpr (fun a : Fin 4 => velocity_germ h a)] with w hd hv
  dsimp only [oneDerivative]
  rw [hd]
  simp_rw [hv]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M)

theorem global_joint_gradient (A : ℝ → MatrixConnection rank)
    (hA : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain => A z.1 z.2 i))
    {z : ℝ×Domain} (hz : z.2∈(chartAt Domain p).target) (n j : Fin 4) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : ℝ×Domain => oneDerivative (metric p) (A w.1) (velocity A w.1) w.2 n j) z := by
  have hΓ (a : Fin 4) : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : ℝ×Domain => MetricChristoffelCurvature.christoffel (metric p) w.2 a n j) z :=
    ((NodeIntrinsicCurvatureDerivative.gamma_smooth (p := p) a n j).contDiffAt
      ((chartAt Domain p).open_target.mem_nhds hz)).comp z contDiffAt_snd
  exact ((joint_covariant A hA (fun w : ℝ×Domain => velocity A w.1 w.2 j)
    (joint_velocity A hA j) n).contDiffAt).sub
      (ContDiffAt.sum (fun a _ => (hΓ a).smul (joint_velocity A hA a).contDiffAt))

section Source
variable {T : ℝ} {V : Set Domain} (hV : IsOpen V) (B : ℝ → MatrixConnection rank)
  (hB : ∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain => B z.1 z.2 j) (Ioo 0 T×ˢV))

include hV hB in
theorem joint_gradient {t : ℝ} (ht : t∈Ioo 0 T) {x : Domain} (hx : x∈V)
    (hTarget : x∈(chartAt Domain p).target) (n j : Fin 4) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : ℝ×Domain => oneDerivative (metric p) (B w.1) (velocity B w.1) w.2 n j) (t,x) := by
  obtain ⟨A,hA,he⟩ := exists_smooth_germ B (isOpen_Ioo.prod hV) hB (show (t,x)∈Ioo 0 T×ˢV from ⟨ht,hx⟩)
  exact (global_joint_gradient p A hA hTarget n j).congr_of_eventuallyEq
    (oneDerivative_velocity_germ A B (metric p) he n j).symm

def tensorField (t : ℝ) (x : Domain) : TensorFiber rank :=
  WithLp.toLp 2 (fun n : Fin 4 => WithLp.toLp 2 (fun j : Fin 4 =>
    oneDerivative (metric p) (B t) (velocity B t) x n j))

include hV hB in
theorem tensorField_joint_continuousAt {t : ℝ} (ht : t∈Ioo 0 T) {x : Domain} (hx : x∈V)
    (hTarget : x∈(chartAt Domain p).target) :
    ContinuousAt (fun w : ℝ×Domain => tensorField p B w.1 w.2) (t,x) := by
  have hi (n : Fin 4) : ContinuousAt (fun w : ℝ×Domain =>
      WithLp.toLp 2 (fun j : Fin 4 => oneDerivative (metric p) (B w.1) (velocity B w.1) w.2 n j)) (t,x) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => MatrixFiber rank)).symm.continuous.continuousAt.comp
      (continuousAt_pi.mpr (fun j => (joint_gradient p hV B hB ht hx hTarget n j).continuousAt))
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => CoefficientFiber rank)).symm.continuous.continuousAt.comp
    (continuousAt_pi.mpr hi)

variable (s : IntrinsicMetricPatch.Patch p) (hKV : s.K⊆V)

include hV hB hKV in
theorem tensor_memLp {t : ℝ} (ht : t∈Ioo 0 T) : MemLp (tensorField p B t) 2 (domainMeasure s.U) := by
  have hc : ContinuousOn (tensorField p B t) s.K := by
    intro x hx
    exact ((tensorField_joint_continuousAt p hV B hB ht (hKV hx) (s.compact_target hx)).comp
      (f := fun y : Domain => (t,y)) (x := x) (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  obtain ⟨C,hC⟩ := s.compact.exists_bound_of_continuousOn hc
  letI : IsFiniteMeasure ((volume : Measure Domain).restrict s.U) :=
    show IsFiniteMeasure (domainMeasure s.U) from inferInstance
  apply MemLp.of_bound ((hc.mono s.patch_compact).aestronglyMeasurable s.open_patch.measurableSet) C
  filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with x hx
  exact hC x (s.patch_compact hx)

def tensorClass {t : ℝ} (ht : t∈Ioo 0 T) : Lp (TensorFiber rank) 2 (domainMeasure s.U) :=
  (tensor_memLp p hV B hB s hKV ht).toLp (tensorField p B t)

theorem tensorClass_ae {t : ℝ} (ht : t∈Ioo 0 T) :
    tensorClass p hV B hB s hKV ht =ᵐ[domainMeasure s.U] tensorField p B t := MemLp.coeFn_toLp _

def tensorPath (t : ℝ) : Lp (TensorFiber rank) 2 (domainMeasure s.U) :=
  PositiveTimeExtension.value (fun _t ht => tensorClass p hV B hB s hKV ht) t

theorem tensorPath_ae {t : ℝ} (ht : t∈Ioo 0 T) :
    tensorPath p hV B hB s hKV t =ᵐ[domainMeasure s.U] tensorField p B t := by
  rw [tensorPath,PositiveTimeExtension.value,dite_eq_left ht]
  exact tensorClass_ae p hV B hB s hKV ht

theorem tensorPath_continuousOn : ContinuousOn (tensorPath p hV B hB s hKV) (Ioo 0 T) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  exact CompactLpFamilyContinuity.continuousAt s.U s.K s.open_patch.measurableSet s.compact s.patch_compact
    (tensorField p B) (tensorPath p hV B hB s hKV) (isOpen_Ioo.mem_nhds ht)
    (fun _ hτ => tensorPath_ae p hV B hB s hKV hτ)
    (fun _ hx => tensorField_joint_continuousAt p hV B hB ht (hKV hx) (s.compact_target hx))

variable (φ : Domain → ℝ) (hφ : ContinuousOn φ (chartAt Domain p).target)

def weightedPath (t : ℝ) : Lp (TensorFiber rank) 2 (domainMeasure s.U) :=
  CompactScalarGradient.multiply s.window φ hφ 2 (tensorPath p hV B hB s hKV t)

theorem weightedPath_ae {t : ℝ} (ht : t∈Ioo 0 T) :
    weightedPath p hV B hB s hKV φ hφ t =ᵐ[domainMeasure s.U] fun x => φ x • tensorField p B t x := by
  filter_upwards [CompactScalarGradient.multiply_ae s.window φ hφ 2 (tensorPath p hV B hB s hKV t),
    tensorPath_ae p hV B hB s hKV ht] with x hm hq
  exact hm.trans (congrArg (fun F : TensorFiber rank => φ x • F) hq)

theorem weightedPath_continuousOn : ContinuousOn (weightedPath p hV B hB s hKV φ hφ) (Ioo 0 T) :=
  (CompactScalarGradient.multiply s.window φ hφ 2).continuous.comp_continuousOn
    (tensorPath_continuousOn p hV B hB s hKV)

def nativeDissipation (t : ℝ) : ℝ :=
  inner ℝ (weightedPath p hV B hB s hKV φ hφ t)
    (MetricPatchWeakPairing.twoOperator (V := MatrixFiber rank) s (weightedPath p hV B hB s hKV φ hφ t))

def dissipation (t : ℝ) : ℝ :=
  ∫ x,φ x^2*MetricOneFormCompactGreen.gradientDensity p (B t) (velocity B t) x

theorem nativeDissipation_continuousOn : ContinuousOn (nativeDissipation p hV B hB s hKV φ hφ) (Ioo 0 T) :=
  (weightedPath_continuousOn p hV B hB s hKV φ hφ).inner
    ((MetricPatchWeakPairing.twoOperator (V := MatrixFiber rank) s).continuous.comp_continuousOn
      (weightedPath_continuousOn p hV B hB s hKV φ hφ))

/-- Actual scalar multiplication preserves the full ordered two-tensor
normalization: twice the half-ordered pairing is the complete norm. -/
theorem scalar_tensor_pair (H : Matrix (Fin 4) (Fin 4) ℝ) (ρ c : ℝ)
    (F : Fin 4 → Fin 4 → MatrixFiber rank) :
    2*(ρ*((1/2 : ℝ)*(∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,∑ l : Fin 4,
      (H i j*H k l)*inner ℝ (c • F i k) (c • F j l))))=
      c^2*(ρ*(∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,∑ l : Fin 4,
        (H i j*H k l)*inner ℝ (F i k) (F j l))) := by
  simp only [real_inner_smul_left,real_inner_smul_right,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem metric_integrand_ae {t : ℝ} (ht : t∈Ioo 0 T) :
    (fun x => 2*MetricPatchWeakPairing.twoIntegrand s (weightedPath p hV B hB s hKV φ hφ t)
      (weightedPath p hV B hB s hKV φ hφ t) x) =ᵐ[domainMeasure s.U]
      fun x => φ x^2*MetricOneFormCompactGreen.gradientDensity p (B t) (velocity B t) x := by
  filter_upwards [weightedPath_ae p hV B hB s hKV φ hφ ht,
    ae_restrict_mem s.open_patch.measurableSet] with x hq hx
  unfold MetricPatchWeakPairing.twoIntegrand
  rw [hq,MetricOneFormCompactGreen.gradientDensity_eq_normSq p (B t) (velocity B t) (s.patch_target hx),
    RiemannianChartVolume.density_eq p (s.patch_target hx)]
  simp only [tensorField,PiLp.smul_apply,PiLp.toLp_apply,ManifoldIntrinsicEnergy.tensorNormSq]
  exact scalar_tensor_pair ((metric p x)⁻¹) (ChartMetricGram.density (metric p) x) (φ x) _

theorem nativeDissipation_eq_integral (hφU : tsupport φ⊆s.U) {t : ℝ} (ht : t∈Ioo 0 T) :
    nativeDissipation p hV B hB s hKV φ hφ t=dissipation p B φ t := by
  let F : Lp (TensorFiber rank) 2 (domainMeasure s.U) := weightedPath p hV B hB s hKV φ hφ t
  have he : nativeDissipation p hV B hB s hKV φ hφ t=2*MetricPatchWeakPairing.twoPair s F F := by
    change inner ℝ F (MetricPatchWeakPairing.twoOperator (V := MatrixFiber rank) s F)=2*((1/2 : ℝ)*inner ℝ F (MetricPatchWeakPairing.twoOperator (V := MatrixFiber rank) s F))
    ring
  calc
    _ = _ := he
    _ = ∫ x,2*MetricPatchWeakPairing.twoIntegrand s F F x ∂domainMeasure s.U := by
      rw [MetricPatchWeakPairing.two_eq_integral,integral_const_mul]
    _ = ∫ x,φ x^2*MetricOneFormCompactGreen.gradientDensity p (B t) (velocity B t) x ∂domainMeasure s.U :=
      integral_congr_ae (metric_integrand_ae p hV B hB s hKV φ hφ ht)
    _ = _ := MetricCutoffEnergyIntegrands.cutoff_integral_eq s.U s.open_patch.measurableSet φ _ hφU

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem dissipation_nonneg (hφU : tsupport φ⊆s.U) (t : ℝ) : 0≤dissipation p B φ t :=
  integral_nonneg (MetricOneFormCompactGreen.cutoff_gradient_nonneg p s.patch_target (B t) (velocity B t) φ hφU)

theorem weightedPath_zero {t : ℝ} (ht : t∉Ioo 0 T) : weightedPath p hV B hB s hKV φ hφ t=0 := by
  unfold weightedPath tensorPath PositiveTimeExtension.value
  rw [dite_eq_right ht,map_zero]

theorem nativeDissipation_zero {t : ℝ} (ht : t∉Ioo 0 T) : nativeDissipation p hV B hB s hKV φ hφ t=0 := by
  rw [nativeDissipation,weightedPath_zero p hV B hB s hKV φ hφ ht,inner_zero_left]

theorem nativeDissipation_nonneg (hφU : tsupport φ⊆s.U) (t : ℝ) :
    0≤nativeDissipation p hV B hB s hKV φ hφ t := by
  by_cases ht : t∈Ioo 0 T
  · rw [nativeDissipation_eq_integral p hV B hB s hKV φ hφ hφU ht]
    exact dissipation_nonneg p B s φ hφU t
  · rw [nativeDissipation_zero p hV B hB s hKV φ hφ ht]

include hV hB hKV hφ in
/-- Only the positive strip is used. In particular this makes no claim
that the joint source is smooth at its terminal time T. -/
theorem dissipation_continuousOn (hφU : tsupport φ⊆s.U) : ContinuousOn (dissipation p B φ) (Ioo 0 T) :=
  (nativeDissipation_continuousOn p hV B hB s hKV φ hφ).congr
    (fun _ ht => (nativeDissipation_eq_integral p hV B hB s hKV φ hφ hφU ht).symm)

include hV hB hKV hφ in
theorem dissipation_continuousOn_ioc (hφU : tsupport φ⊆s.U) {τ : ℝ} (hτ : τ<T) :
    ContinuousOn (dissipation p B φ) (Ioc 0 τ) :=
  (dissipation_continuousOn p hV B hB s hKV φ hφ hφU).mono (fun _ ht => ⟨ht.1,ht.2.trans_lt hτ⟩)

include hV hB hKV hφ in
theorem dissipation_aestronglyMeasurable_ioc (hφU : tsupport φ⊆s.U) {τ : ℝ} (hτ : τ<T) :
    AEStronglyMeasurable (dissipation p B φ) (volume.restrict (Ioc 0 τ)) :=
  (dissipation_continuousOn_ioc p hV B hB s hKV φ hφ hφU hτ).aestronglyMeasurable measurableSet_Ioc

/-- This is a genuine global strongly measurable zero extension of the
positive-time dissipation, without prescribing a gradient trace at zero. -/
theorem nativeDissipation_stronglyMeasurable : StronglyMeasurable (nativeDissipation p hV B hB s hKV φ hφ) := by
  classical
  have hm := (nativeDissipation_continuousOn p hV B hB s hKV φ hφ).measurable_piecewise
    (show ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Ioo (0 : ℝ) T)ᶜ from continuousOn_const) measurableSet_Ioo
  have he : (Ioo (0 : ℝ) T).piecewise (nativeDissipation p hV B hB s hKV φ hφ) (fun _ => 0)=
      nativeDissipation p hV B hB s hKV φ hφ := by
    funext t
    by_cases ht : t∈Ioo 0 T
    · exact Set.piecewise_eq_of_mem _ _ _ ht
    · rw [Set.piecewise_eq_of_notMem _ _ _ ht,nativeDissipation_zero p hV B hB s hKV φ hφ ht]
  rw [he] at hm
  exact hm.stronglyMeasurable

end Source
end
end YangMillsUniqueness.Geometry.JointSmoothMetricCutoffVelocityDissipation
