import YangMillsUniqueness.Geometry.FixedRoughSmoothTimeVelocity
import YangMillsUniqueness.Geometry.JointSmoothMetricCodifferentialTime
import YangMillsUniqueness.Geometry.MetricPatchSymmetricForm

/-! Actual strong L2 differentiation of a joint smooth source velocity and
its metric-volume energy on a fixed compact patch. The classical source
equation is retained explicitly only in the linearized-PDE specialization. -/
namespace YangMillsUniqueness.Geometry.JointSmoothMetricVelocityEnergy
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric Filter Gauge
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

variable {rank : ℕ} {T : ℝ} {V : Set Domain} (hV : IsOpen V)
  (B : ℝ → MatrixConnection rank)
  (hB : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain => B z.1 z.2 i) (Ioo 0 T×ˢV))

def accelerationField (t : ℝ) (x : Domain) : CoefficientFiber rank :=
  fderiv ℝ (fun z : ℝ×Domain => JointSmoothSourceVelocity.velocityField B z.1 z.2) (t,x) (1,0)

include hV hB in
theorem velocityField_contDiffAt {t : ℝ} (ht : t∈Ioo 0 T) {x : Domain} (hx : x∈V) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain => JointSmoothSourceVelocity.velocityField B z.1 z.2) (t,x) := by
  have hd := (JointSmoothSourceVelocity.field_joint B hB).contDiffAt
    ((isOpen_Ioo.prod hV).mem_nhds (show (t,x)∈Ioo 0 T×ˢV from ⟨ht,hx⟩))
  exact (hd.fderiv_right (by simp)).clm_apply contDiffAt_const

include hV hB in
theorem acceleration_continuousAt {t : ℝ} (ht : t∈Ioo 0 T) {x : Domain} (hx : x∈V) :
    ContinuousAt (fun z : ℝ×Domain => accelerationField B z.1 z.2) (t,x) := by
  have hd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fderiv ℝ (fun z : ℝ×Domain => JointSmoothSourceVelocity.velocityField B z.1 z.2)) (t,x) :=
    (velocityField_contDiffAt hV B hB ht hx).fderiv_right (by simp)
  exact (hd.clm_apply contDiffAt_const).continuousAt

include hV hB in
theorem velocityField_hasDerivAt {t : ℝ} (ht : t∈Ioo 0 T) {x : Domain} (hx : x∈V) :
    HasDerivAt (fun τ => JointSmoothSourceVelocity.velocityField B τ x) (accelerationField B t x) t := by
  have hd := (velocityField_contDiffAt hV B hB ht hx).differentiableAt (by simp)
  exact hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

include hV hB in
theorem velocityField_component_eq {t : ℝ} (ht : t∈Ioo 0 T) {x : Domain} (hx : x∈V) (j : Fin 4) :
    JointSmoothSourceVelocity.velocityField B t x j=JointSmoothCurvatureTimeVariation.velocity B t x j :=
  (JointSmoothSourceVelocity.velocityField_apply hV B hB ht hx j).trans
    (JointSmoothCurvatureTimeVariation.velocity_eq_deriv_on B (isOpen_Ioo.prod hV) hB
      (show (t,x)∈Ioo 0 T×ˢV from ⟨ht,hx⟩) j).symm

include hV hB in
theorem accelerationField_eq_linearized (g : MetricChristoffelCurvature.MetricField)
    (hYM : JointSmoothMetricCodifferentialTime.SourceYangMills B (U := Ioo 0 T×ˢV) g)
    {t : ℝ} (ht : t∈Ioo 0 T) {x : Domain} (hx : x∈V) (j : Fin 4) :
    accelerationField B t x j=
      -JointSmoothMetricCodifferentialTime.codifferential g (B t)
        (fun y k l => JointSmoothCurvatureTimeVariation.curvatureVelocity B t y k l) x j+
      JointSmoothMetricCodifferentialTime.reaction g (JointSmoothCurvatureTimeVariation.velocity B t)
        (fun y k l => CoordinateCurvature.curvature (B t) y k l) x j := by
  have hp := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j).hasFDerivAt.comp_hasDerivAt t
    (velocityField_hasDerivAt hV B hB ht hx)
  have hl := JointSmoothMetricCodifferentialTime.velocity_hasDerivAt_of_source_yangMills B
    (isOpen_Ioo.prod hV) hB g hYM (show (t,x)∈Ioo 0 T×ˢV from ⟨ht,hx⟩) j
  have he : (fun τ => JointSmoothSourceVelocity.velocityField B τ x j) =ᶠ[𝓝 t]
      fun τ => JointSmoothCurvatureTimeVariation.velocity B τ x j := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
    exact velocityField_component_eq hV B hB hτ hx j
  exact hp.unique (hl.congr_of_eventuallyEq he)

section Patch
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p) (hKV : s.K⊆V)
local notation "μ" => domainMeasure s.U

include hV hB hKV in
omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem acceleration_memLp {t : ℝ} (ht : t∈Ioo 0 T) :
    MemLp (accelerationField B t) 2 μ := by
  have hc : ContinuousOn (accelerationField B t) s.K := by
    intro x hx
    exact ((acceleration_continuousAt hV B hB ht (hKV hx)).comp
      (f := fun y : Domain => (t,y)) (x := x)
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  obtain ⟨C,hC⟩ := s.compact.exists_bound_of_continuousOn hc
  letI : IsFiniteMeasure ((volume : Measure Domain).restrict s.U) :=
    show IsFiniteMeasure (domainMeasure s.U) from inferInstance
  apply MemLp.of_bound ((hc.mono s.patch_compact).aestronglyMeasurable s.open_patch.measurableSet) C
  filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with x hx
  exact hC x (s.patch_compact hx)

def accelerationClass {t : ℝ} (ht : t∈Ioo 0 T) : Lp (CoefficientFiber rank) 2 μ :=
  (acceleration_memLp hV B hB s hKV ht).toLp (accelerationField B t)

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem accelerationClass_ae {t : ℝ} (ht : t∈Ioo 0 T) :
    accelerationClass hV B hB s hKV ht =ᵐ[μ] accelerationField B t := MemLp.coeFn_toLp _

def velocityPath : ℝ → Lp (CoefficientFiber rank) 2 μ :=
  PositiveTimeExtension.value (fun t ht => JointSmoothSourceVelocity.velocityClass
    hV B hB s.open_patch.measurableSet s.compact s.patch_compact hKV (t := t) ht)

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem velocityPath_ae {t : ℝ} (ht : t∈Ioo 0 T) :
    velocityPath hV B hB s hKV t =ᵐ[μ] JointSmoothSourceVelocity.velocityField B t := by
  rw [velocityPath,PositiveTimeExtension.value,dite_eq_left ht]
  exact JointSmoothSourceVelocity.velocityClass_ae hV B hB s.open_patch.measurableSet
    s.compact s.patch_compact hKV ht

include hV hB hKV in
omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem velocityPath_hasDerivAt {t : ℝ} (ht : t∈Ioo 0 T) :
    HasDerivAt (velocityPath hV B hB s hKV) (accelerationClass hV B hB s hKV ht) t :=
  CompactLpTimeDerivative.hasDerivAt s.U s.K s.open_patch.measurableSet s.compact s.patch_compact
    (JointSmoothSourceVelocity.velocityField B) (accelerationField B)
    (velocityPath hV B hB s hKV) (accelerationClass hV B hB s hKV ht)
    (isOpen_Ioo.mem_nhds ht) (fun _ hs => velocityPath_ae hV B hB s hKV hs)
    (accelerationClass_ae hV B hB s hKV ht)
    (fun _ hs _ hx => velocityField_hasDerivAt hV B hB hs (hKV hx))
    (fun _ hx => acceleration_continuousAt hV B hB ht (hKV hx))

def energy (t : ℝ) : ℝ := s.oneEnergy (velocityPath hV B hB s hKV t)

include hV hB hKV in
theorem energy_hasDerivAt {t : ℝ} (ht : t∈Ioo 0 T) :
    HasDerivAt (energy hV B hB s hKV)
      (2*MetricPatchWeakPairing.onePair s (accelerationClass hV B hB s hKV ht)
        (velocityPath hV B hB s hKV t)) t := by
  have hq := velocityPath_hasDerivAt hV B hB s hKV ht
  have ho := (MetricPatchWeakPairing.oneOperator s).hasFDerivAt.comp_hasDerivAt t hq
  have he := hq.inner ℝ ho
  convert he using 1
  · funext τ
    exact (MetricPatchSymmetricForm.diagonal_eq_energy s _).symm
  · change 2*MetricPatchWeakPairing.onePair s _ _ =
      MetricPatchWeakPairing.onePair s _ _+MetricPatchWeakPairing.onePair s _ _
    rw [MetricPatchSymmetricForm.onePair_symm s (velocityPath hV B hB s hKV t)]
    ring

include hV hB hKV in
theorem energy_eq_integral {t : ℝ} (ht : t∈Ioo 0 T) :
    energy hV B hB s hKV t=∫ x,RiemannianChartVolume.density p x*
      (∑ i : Fin 4,∑ j : Fin 4,(metric p x)⁻¹ i j*
        inner ℝ (JointSmoothCurvatureTimeVariation.velocity B t x i)
          (JointSmoothCurvatureTimeVariation.velocity B t x j)) ∂μ := by
  rw [energy,←MetricPatchSymmetricForm.diagonal_eq_energy,MetricPatchWeakPairing.one_eq_integral]
  apply integral_congr_ae
  filter_upwards [velocityPath_ae hV B hB s hKV ht,ae_restrict_mem s.open_patch.measurableSet] with x hq hx
  unfold MetricPatchWeakPairing.oneIntegrand
  rw [hq]
  simp_rw [velocityField_component_eq hV B hB ht (hKV (s.patch_compact hx))]

def linearizedDensity (t : ℝ) (x : Domain) : ℝ :=
  RiemannianChartVolume.density p x*(∑ i : Fin 4,∑ j : Fin 4,(metric p x)⁻¹ i j*
    inner ℝ
      (-JointSmoothMetricCodifferentialTime.codifferential (metric p) (B t)
        (fun y k l => JointSmoothCurvatureTimeVariation.curvatureVelocity B t y k l) x i+
        JointSmoothMetricCodifferentialTime.reaction (metric p) (JointSmoothCurvatureTimeVariation.velocity B t)
          (fun y k l => CoordinateCurvature.curvature (B t) y k l) x i)
      (JointSmoothCurvatureTimeVariation.velocity B t x j))

include hV hB hKV in
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem acceleration_pair_integrand_ae
    (hYM : JointSmoothMetricCodifferentialTime.SourceYangMills B (U := Ioo 0 T×ˢV) (metric p))
    {t : ℝ} (ht : t∈Ioo 0 T) :
    MetricPatchWeakPairing.oneIntegrand s (accelerationClass hV B hB s hKV ht)
      (velocityPath hV B hB s hKV t) =ᵐ[μ] linearizedDensity (p := p) B t := by
  filter_upwards [accelerationClass_ae hV B hB s hKV ht,velocityPath_ae hV B hB s hKV ht,
    ae_restrict_mem s.open_patch.measurableSet] with x ha hq hx
  unfold MetricPatchWeakPairing.oneIntegrand linearizedDensity
  rw [ha,hq]
  simp_rw [accelerationField_eq_linearized hV B hB (metric p) hYM ht (hKV (s.patch_compact hx)),
    velocityField_component_eq hV B hB ht (hKV (s.patch_compact hx))]

include hV hB hKV in
theorem linearizedDensity_integrable
    (hYM : JointSmoothMetricCodifferentialTime.SourceYangMills B (U := Ioo 0 T×ˢV) (metric p))
    {t : ℝ} (ht : t∈Ioo 0 T) : Integrable (linearizedDensity (p := p) B t) μ :=
  (MetricPatchWeakPairing.one_integrable s (accelerationClass hV B hB s hKV ht)
    (velocityPath hV B hB s hKV t)).congr (acceleration_pair_integrand_ae hV B hB s hKV hYM ht)

include hV hB hKV in
theorem energy_hasDerivAt_source_yangMills
    (hYM : JointSmoothMetricCodifferentialTime.SourceYangMills B (U := Ioo 0 T×ˢV) (metric p))
    {t : ℝ} (ht : t∈Ioo 0 T) :
    HasDerivAt (energy hV B hB s hKV) (2*∫ x,linearizedDensity (p := p) B t x ∂μ) t := by
  have he := energy_hasDerivAt hV B hB s hKV ht
  rw [MetricPatchWeakPairing.one_eq_integral] at he
  rw [integral_congr_ae (acceleration_pair_integrand_ae hV B hB s hKV hYM ht)] at he
  exact he

theorem oneEnergy_integrable {ν : Measure ℝ} (q : ℝ → Lp (CoefficientFiber rank) 2 μ)
    (hq : MemLp q 2 ν) : Integrable (fun t => s.oneEnergy (q t)) ν := by
  let Q := hq.toLp q
  have hQ : Q =ᵐ[ν] q := MemLp.coeFn_toLp _
  apply (L2.integrable_inner (𝕜 := ℝ) Q ((MetricPatchWeakPairing.oneOperator s).compLp Q)).congr
  filter_upwards [hQ,(MetricPatchWeakPairing.oneOperator s).coeFn_compLp Q] with t hQt hOt
  rw [hOt,hQt]
  exact MetricPatchSymmetricForm.diagonal_eq_energy s (q t)

theorem energy_integrable {ν : Measure ℝ} (hq : MemLp (velocityPath hV B hB s hKV) 2 ν) :
    Integrable (energy hV B hB s hKV) ν := oneEnergy_integrable s _ hq

theorem energy_nonneg (t : ℝ) : 0≤energy hV B hB s hKV t := by
  rw [energy,←MetricPatchSymmetricForm.diagonal_eq_energy]
  exact MetricPatchSymmetricForm.diagonal_nonneg s _

end Patch

section ActualWeakFlow
open CocycleWeakFlowSetting HilbertCurvature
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
  {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  (hKV : (CompactBundleCover.patches i).K⊆V)
  (hImage : ∀ t∈Ioo 0 T,MetricRoughGaugeLocalEquation.localConnection G c i S D hG
    (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)) =ᵐ[domainMeasure (CompactBundleCover.patches i).U]
      SmoothConnectionGauge.valueField (B t))

include hImage in
theorem actual_source_energy_integrable (hT : 0<T) :
    Integrable (energy hV B hB (CompactBundleCover.patches i) hKV) (volume.restrict (Icc 0 T)) := by
  apply energy_integrable
  exact FixedRoughSmoothTimeVelocity.extendedSmoothVelocity_memLp G c i S D hG u hV hKV B hB hImage hT

end ActualWeakFlow
end
end YangMillsUniqueness.Geometry.JointSmoothMetricVelocityEnergy
