import YangMillsUniqueness.Geometry.JointSmoothMetricVelocityEnergy
import YangMillsUniqueness.Geometry.FixedRoughSmoothSourceEquation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The actual fixed-patch source velocity energy has a genuine primitive
identity on every closed positive-time strip. No initial trace is assumed. -/
namespace YangMillsUniqueness.Geometry.JointSmoothMetricVelocityEnergyPrimitive
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric Filter Gauge
open WeakCoulombAlignment ManifoldTangentMetric JointSmoothMetricVelocityEnergy
open scoped Bundle Topology ENNReal ContDiff BigOperators Interval
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {T : ℝ} {V : Set Domain} (hV : IsOpen V)
  (B : ℝ → MatrixConnection rank)
  (hB : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain => B z.1 z.2 i) (Ioo 0 T×ˢV))
  {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p) (hKV : s.K⊆V)
local notation "μ" => domainMeasure s.U

def accelerationPath : ℝ → Lp (CoefficientFiber rank) 2 μ :=
  PositiveTimeExtension.value (fun _t ht => accelerationClass hV B hB s hKV ht)

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem accelerationPath_ae {t : ℝ} (ht : t∈Ioo 0 T) :
    accelerationPath hV B hB s hKV t =ᵐ[μ] accelerationField B t := by
  rw [accelerationPath,PositiveTimeExtension.value,dite_eq_left ht]
  exact accelerationClass_ae hV B hB s hKV ht

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem accelerationPath_continuousOn : ContinuousOn (accelerationPath hV B hB s hKV) (Ioo 0 T) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  exact CompactLpFamilyContinuity.continuousAt s.U s.K s.open_patch.measurableSet s.compact s.patch_compact
    (accelerationField B) (accelerationPath hV B hB s hKV) (isOpen_Ioo.mem_nhds ht)
    (fun _ hτ => accelerationPath_ae hV B hB s hKV hτ)
    (fun _ hx => acceleration_continuousAt hV B hB ht (hKV hx))

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem velocityPath_continuousOn : ContinuousOn (velocityPath hV B hB s hKV) (Ioo 0 T) :=
  JointSmoothSourceVelocity.extended_continuousOn hV B hB s.open_patch.measurableSet s.compact s.patch_compact hKV

def energyDerivative (t : ℝ) : ℝ :=
  2*MetricPatchWeakPairing.onePair s (accelerationPath hV B hB s hKV t) (velocityPath hV B hB s hKV t)

theorem energyDerivative_continuousOn : ContinuousOn (energyDerivative hV B hB s hKV) (Ioo 0 T) :=
  continuousOn_const.mul ((accelerationPath_continuousOn hV B hB s hKV).inner
    ((MetricPatchWeakPairing.oneOperator s).continuous.comp_continuousOn
      (velocityPath_continuousOn hV B hB s hKV)))

theorem energy_hasDerivAt {t : ℝ} (ht : t∈Ioo 0 T) :
    HasDerivAt (energy hV B hB s hKV) (energyDerivative hV B hB s hKV t) t := by
  have he := JointSmoothMetricVelocityEnergy.energy_hasDerivAt hV B hB s hKV ht
  simpa only [energyDerivative,accelerationPath,PositiveTimeExtension.value,dite_eq_left ht] using he

theorem energy_identity {a b : ℝ} (hab : a≤b) (ha : 0<a) (hb : b<T) :
    energy hV B hB s hKV b-energy hV B hB s hKV a=
      ∫ t in a..b,energyDerivative hV B hB s hKV t := by
  have hsub : uIcc a b⊆Ioo (0 : ℝ) T := by
    rw [uIcc_of_le hab]
    exact fun _ ht => ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ ht => energy_hasDerivAt hV B hB s hKV (hsub ht))
    ((energyDerivative_continuousOn hV B hB s hKV).mono hsub).intervalIntegrable).symm

theorem energyDerivative_eq_linearized
    (hYM : JointSmoothMetricCodifferentialTime.SourceYangMills B (U := Ioo 0 T×ˢV) (metric p))
    {t : ℝ} (ht : t∈Ioo 0 T) :
    energyDerivative hV B hB s hKV t=2*∫ x,linearizedDensity (p := p) B t x ∂μ := by
  exact (energy_hasDerivAt hV B hB s hKV ht).unique
    (energy_hasDerivAt_source_yangMills hV B hB s hKV hYM ht)

theorem source_yangMills_energy_identity
    (hYM : JointSmoothMetricCodifferentialTime.SourceYangMills B (U := Ioo 0 T×ˢV) (metric p))
    {a b : ℝ} (hab : a≤b) (ha : 0<a) (hb : b<T) :
    energy hV B hB s hKV b-energy hV B hB s hKV a=
      2*∫ t in a..b,∫ x,linearizedDensity (p := p) B t x ∂μ := by
  rw [energy_identity hV B hB s hKV hab ha hb,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  exact energyDerivative_eq_linearized hV B hB s hKV hYM
    ⟨ha.trans_le (uIcc_of_le hab ▸ ht).1,(uIcc_of_le hab ▸ ht).2.trans_lt hb⟩

theorem energy_continuousOn : ContinuousOn (energy hV B hB s hKV) (Ioo 0 T) :=
  fun _ ht => (energy_hasDerivAt hV B hB s hKV ht).continuousAt.continuousWithinAt

theorem weighted_energy_hasDerivAt {t : ℝ} (ht : t∈Ioo 0 T) :
    HasDerivAt (fun τ => τ*energy hV B hB s hKV τ)
      (energy hV B hB s hKV t+t*energyDerivative hV B hB s hKV t) t := by
  simpa only [Pi.mul_def,id_eq,one_mul] using (hasDerivAt_id t).mul (energy_hasDerivAt hV B hB s hKV ht)

theorem weighted_energy_identity {a b : ℝ} (hab : a≤b) (ha : 0<a) (hb : b<T) :
    b*energy hV B hB s hKV b-a*energy hV B hB s hKV a=
      ∫ t in a..b,(energy hV B hB s hKV t+t*energyDerivative hV B hB s hKV t) := by
  have hsub : uIcc a b⊆Ioo (0 : ℝ) T := by
    rw [uIcc_of_le hab]
    exact fun _ ht => ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have hc : ContinuousOn (fun t => energy hV B hB s hKV t+t*energyDerivative hV B hB s hKV t)
      (Ioo 0 T) := (energy_continuousOn hV B hB s hKV).add
        (continuousOn_id.mul (energyDerivative_continuousOn hV B hB s hKV))
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ ht => weighted_energy_hasDerivAt hV B hB s hKV (hsub ht))
    (hc.mono hsub).intervalIntegrable).symm

theorem source_yangMills_weighted_energy_identity
    (hYM : JointSmoothMetricCodifferentialTime.SourceYangMills B (U := Ioo 0 T×ˢV) (metric p))
    {a b : ℝ} (hab : a≤b) (ha : 0<a) (hb : b<T) :
    b*energy hV B hB s hKV b-a*energy hV B hB s hKV a=
      ∫ t in a..b,(energy hV B hB s hKV t+2*t*∫ x,linearizedDensity (p := p) B t x ∂μ) := by
  rw [weighted_energy_identity hV B hB s hKV hab ha hb]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [energyDerivative_eq_linearized hV B hB s hKV hYM
    ⟨ha.trans_le (uIcc_of_le hab ▸ ht).1,(uIcc_of_le hab ▸ ht).2.trans_lt hb⟩]
  ring

include hB hKV in
omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem joint_on_patch : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞)
    (fun z : ℝ×Domain => B z.1 z.2 i) (Ioo 0 T×ˢs.U) :=
  fun i => (hB i).mono (fun _ hz => ⟨hz.1,hKV (s.patch_compact hz.2)⟩)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem acceleration_pair_integrand_patch_ae
    (hYM : JointSmoothMetricCodifferentialTime.SourceYangMills B (U := Ioo 0 T×ˢs.U) (metric p))
    {t : ℝ} (ht : t∈Ioo 0 T) :
    MetricPatchWeakPairing.oneIntegrand s (accelerationClass hV B hB s hKV ht)
      (velocityPath hV B hB s hKV t) =ᵐ[μ] linearizedDensity (p := p) B t := by
  filter_upwards [accelerationClass_ae hV B hB s hKV ht,velocityPath_ae hV B hB s hKV ht,
    ae_restrict_mem s.open_patch.measurableSet] with x ha hq hx
  unfold MetricPatchWeakPairing.oneIntegrand linearizedDensity
  rw [ha,hq]
  simp_rw [accelerationField_eq_linearized s.open_patch B (joint_on_patch B hB s hKV)
    (metric p) hYM ht hx,velocityField_component_eq hV B hB ht (hKV (s.patch_compact hx))]

theorem energyDerivative_eq_patch_linearized
    (hYM : JointSmoothMetricCodifferentialTime.SourceYangMills B (U := Ioo 0 T×ˢs.U) (metric p))
    {t : ℝ} (ht : t∈Ioo 0 T) :
    energyDerivative hV B hB s hKV t=2*∫ x,linearizedDensity (p := p) B t x ∂μ := by
  rw [energyDerivative,accelerationPath,PositiveTimeExtension.value,dite_eq_left ht,
    MetricPatchWeakPairing.one_eq_integral,
    integral_congr_ae (acceleration_pair_integrand_patch_ae hV B hB s hKV hYM ht)]

theorem source_yangMills_patch_energy_identity
    (hYM : JointSmoothMetricCodifferentialTime.SourceYangMills B (U := Ioo 0 T×ˢs.U) (metric p))
    {a b : ℝ} (hab : a≤b) (ha : 0<a) (hb : b<T) :
    energy hV B hB s hKV b-energy hV B hB s hKV a=
      2*∫ t in a..b,∫ x,linearizedDensity (p := p) B t x ∂μ := by
  rw [energy_identity hV B hB s hKV hab ha hb,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  exact energyDerivative_eq_patch_linearized hV B hB s hKV hYM
    ⟨ha.trans_le (uIcc_of_le hab ▸ ht).1,(uIcc_of_le hab ▸ ht).2.trans_lt hb⟩

theorem source_yangMills_patch_weighted_energy_identity
    (hYM : JointSmoothMetricCodifferentialTime.SourceYangMills B (U := Ioo 0 T×ˢs.U) (metric p))
    {a b : ℝ} (hab : a≤b) (ha : 0<a) (hb : b<T) :
    b*energy hV B hB s hKV b-a*energy hV B hB s hKV a=
      ∫ t in a..b,(energy hV B hB s hKV t+2*t*∫ x,linearizedDensity (p := p) B t x ∂μ) := by
  rw [weighted_energy_identity hV B hB s hKV hab ha hb]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [energyDerivative_eq_patch_linearized hV B hB s hKV hYM
    ⟨ha.trans_le (uIcc_of_le hab ▸ ht).1,(uIcc_of_le hab ▸ ht).2.trans_lt hb⟩]
  ring

end
end YangMillsUniqueness.Geometry.JointSmoothMetricVelocityEnergyPrimitive
