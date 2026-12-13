import YangMillsUniqueness.Geometry.SmoothMetricSourceEquationRecovery
import YangMillsUniqueness.Geometry.MetricOneFormWeitzenbock
import YangMillsUniqueness.Geometry.JointSmoothMetricVelocityEnergyPrimitive

/-! The actual fixed-frame smooth source satisfies its velocity constraint,
rough velocity evolution and positive-strip energy identity. The source PDE
is derived from the original weak flow, rather than supplied as a premise. -/
namespace YangMillsUniqueness.Geometry.FixedRoughSmoothVelocityEvolution
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open JointSmoothCurvatureTimeVariation JointSmoothMetricCodifferentialTime
open MetricCurvatureNoether MetricOneFormWeitzenbock
open scoped Bundle Topology ENNReal ContDiff BigOperators Interval
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

section LocalSmoothness
variable {rank : ℕ} {T : ℝ} {V : Set Domain} (hV : IsOpen V)
  (B : ℝ → MatrixConnection rank)
  (hB : ∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain => B z.1 z.2 j) (Ioo 0 T×ˢV))
include hV hB in
theorem velocity_spatial_contDiffAt {t : ℝ} (ht : t∈Ioo 0 T) {x : Domain} (hx : x∈V) (j : Fin 4) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => velocity B t y j) x := by
  have hd := (hB j).contDiffAt
    ((isOpen_Ioo.prod hV).mem_nhds (show (t,x)∈Ioo 0 T×ˢV from ⟨ht,hx⟩))
  have hv : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z : ℝ×Domain => velocity B z.1 z.2 j) (t,x) :=
    (hd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
  exact hv.comp x (contDiffAt_const.prodMk contDiffAt_id)
end LocalSmoothness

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
  (hw : WeakGradient (CompactBundleCover.patches i).U S D)
  (hLie : ∀ t∈Ioo 0 T,∀ x∈V,∀ j,B t x j∈G.lie)
  (hImage : ∀ t∈Ioo 0 T,MetricRoughGaugeLocalEquation.localConnection G c i S D hG
    (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)) =ᵐ[
      domainMeasure (CompactBundleCover.patches i).U] SmoothConnectionGauge.valueField (B t))
local notation "s" => CompactBundleCover.patches i
local notation "g" => metric (CompactBundleCover.centers i)

include hV hKV hB hw hLie hImage in
theorem actual_velocity_noether (hT : 0<T) {t : ℝ} (ht : t∈Ioo 0 T) {x : Domain} (hx : x∈(s).U) :
    oneCodifferential g (B t) (velocity B t) x=0 := by
  have he := FixedRoughSmoothSourcePDE.source_yangMills G c i S D hG u hV hKV B hB hw hLie hImage hT
  exact source_velocity_noether (CompactBundleCover.centers i) (B t) (velocity B t)
    (s).open_patch (s).patch_target
    (fun j => (JointSmoothSourceVelocity.spatial_smooth B hB ht j).mono
      (fun _ hy => hKV ((s).patch_compact hy)))
    (fun y hy j => he (t,y) ⟨ht,hy⟩ j) hx

include hV hKV hB hw hLie hImage in
theorem actual_velocity_constraint_derivative_zero (hT : 0<T) {t : ℝ} (ht : t∈Ioo 0 T)
    {x : Domain} (hx : x∈(s).U) (j : Fin 4) :
    CoordinateCovariant.derivative (B t) (fun y => oneCodifferential g (B t) (velocity B t) y) x j=0 := by
  have he : (fun y => oneCodifferential g (B t) (velocity B t) y)=ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(s).open_patch.mem_nhds hx] with y hy
    exact actual_velocity_noether G c i S D hG u hV hKV B hB hw hLie hImage hT ht hy
  rw [covariant_germ (B t) he j]
  simp only [CoordinateCovariant.derivative,fderiv_const_apply,zero_apply,Ring.lie_def,
    mul_zero,zero_mul,sub_self,add_zero]

include hV hKV hB hw hLie hImage in
theorem actual_rough_velocity_hasDerivAt (hT : 0<T) {t : ℝ} (ht : t∈Ioo 0 T)
    {x : Domain} (hx : x∈(s).U) (j : Fin 4) :
    HasDerivAt (fun τ => velocity B τ x j)
      (roughTrace (CompactBundleCover.centers i) (B t) (velocity B t) x j+
        (2 : ℝ) • reaction g (velocity B t) (fun y k l => CoordinateCurvature.curvature (B t) y k l) x j-
          backgroundAction (CompactBundleCover.centers i) (velocity B t) x j) t := by
  have heq := FixedRoughSmoothSourcePDE.source_yangMills G c i S D hG u hV hKV B hB hw hLie hImage hT
  have hpatch := JointSmoothMetricVelocityEnergyPrimitive.joint_on_patch B hB s hKV
  have he := velocity_hasDerivAt_of_source_yangMills B (isOpen_Ioo.prod (s).open_patch) hpatch g heq
    (show (t,x)∈Ioo 0 T×ˢ(s).U from ⟨ht,hx⟩) j
  have hA (a : Fin 4) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => B t y a) x :=
    (JointSmoothSourceVelocity.spatial_smooth B hB ht a).contDiffAt
      (hV.mem_nhds (hKV ((s).patch_compact hx)))
  have hP (a : Fin 4) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => velocity B t y a) x :=
    velocity_spatial_contDiffAt hV B hB ht (hKV ((s).patch_compact hx)) a
  have hh := hodge_identity_reaction (CompactBundleCover.centers i) (B t) (velocity B t)
    ((s).patch_target hx) hA hP j
  rw [actual_velocity_constraint_derivative_zero G c i S D hG u hV hKV B hB hw hLie hImage hT ht hx,
    add_zero] at hh
  change HasDerivAt (fun τ => velocity B τ x j)
    (-codifferential g (B t) (exterior (B t) (velocity B t)) x j+reaction g (velocity B t)
      (fun y k l => CoordinateCurvature.curvature (B t) y k l) x j) t at he
  rw [hh] at he
  convert he using 1
  rw [two_smul]
  abel

def roughRHSField (t : ℝ) (x : Domain) : CoefficientFiber rank := WithLp.toLp 2 (fun j : Fin 4 =>
  roughTrace (CompactBundleCover.centers i) (B t) (velocity B t) x j+
    (2 : ℝ) • reaction g (velocity B t) (fun y k l => CoordinateCurvature.curvature (B t) y k l) x j-
      backgroundAction (CompactBundleCover.centers i) (velocity B t) x j)

include hV hKV hB hw hLie hImage in
theorem actual_accelerationField_eq_rough (hT : 0<T) {t : ℝ} (ht : t∈Ioo 0 T)
    {x : Domain} (hx : x∈(s).U) (j : Fin 4) :
    JointSmoothMetricVelocityEnergy.accelerationField B t x j=roughRHSField G c i B t x j := by
  have hp := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j).hasFDerivAt.comp_hasDerivAt t
    (JointSmoothMetricVelocityEnergy.velocityField_hasDerivAt hV B hB ht (hKV ((s).patch_compact hx)))
  have hr := actual_rough_velocity_hasDerivAt G c i S D hG u hV hKV B hB hw hLie hImage hT ht hx j
  have he : (fun τ => JointSmoothSourceVelocity.velocityField B τ x j)=ᶠ[𝓝 t]
      fun τ => velocity B τ x j := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
    exact JointSmoothMetricVelocityEnergy.velocityField_component_eq hV B hB hτ
      (hKV ((s).patch_compact hx)) j
  exact hp.unique (hr.congr_of_eventuallyEq he)

include hV hKV hB hw hLie hImage in
theorem actual_accelerationClass_rough_ae (hT : 0<T) {t : ℝ} (ht : t∈Ioo 0 T) :
    JointSmoothMetricVelocityEnergy.accelerationClass hV B hB s hKV ht =ᵐ[domainMeasure (s).U]
      roughRHSField G c i B t := by
  filter_upwards [JointSmoothMetricVelocityEnergy.accelerationClass_ae hV B hB s hKV ht,
    ae_restrict_mem (s).open_patch.measurableSet] with x ha hx
  rw [ha]
  apply PiLp.ext
  intro j
  exact actual_accelerationField_eq_rough G c i S D hG u hV hKV B hB hw hLie hImage hT ht hx j

include hV hKV hB hw hLie hImage in
theorem actual_roughRHS_memLp (hT : 0<T) {t : ℝ} (ht : t∈Ioo 0 T) :
    MemLp (roughRHSField G c i B t) 2 (domainMeasure (s).U) :=
  (Lp.memLp (JointSmoothMetricVelocityEnergy.accelerationClass hV B hB s hKV ht)).ae_eq
    (actual_accelerationClass_rough_ae G c i S D hG u hV hKV B hB hw hLie hImage hT ht)

include hV hKV hB hw hLie hImage in
theorem actual_source_weighted_energy_identity (hT : 0<T) {a b : ℝ} (hab : a≤b) (ha : 0<a) (hb : b<T) :
    b*JointSmoothMetricVelocityEnergy.energy hV B hB s hKV b-
      a*JointSmoothMetricVelocityEnergy.energy hV B hB s hKV a=
      ∫ t in a..b,(JointSmoothMetricVelocityEnergy.energy hV B hB s hKV t+
        2*t*∫ x,JointSmoothMetricVelocityEnergy.linearizedDensity (p := CompactBundleCover.centers i) B t x
          ∂domainMeasure (s).U) :=
  JointSmoothMetricVelocityEnergyPrimitive.source_yangMills_patch_weighted_energy_identity hV B hB s hKV
    (FixedRoughSmoothSourcePDE.source_yangMills G c i S D hG u hV hKV B hB hw hLie hImage hT) hab ha hb

end
end YangMillsUniqueness.Geometry.FixedRoughSmoothVelocityEvolution
