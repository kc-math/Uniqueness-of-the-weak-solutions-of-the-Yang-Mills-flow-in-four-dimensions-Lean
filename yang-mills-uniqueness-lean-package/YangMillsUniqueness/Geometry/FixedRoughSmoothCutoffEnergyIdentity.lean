import YangMillsUniqueness.Geometry.JointSmoothMetricCutoffVelocityEnergy
import YangMillsUniqueness.Geometry.FixedRoughSmoothVelocityEvolution
import YangMillsUniqueness.Geometry.MetricOneFormCompactGreen
import YangMillsUniqueness.Geometry.MetricOneFormBackgroundEstimate

/-! Actual localized source-velocity energy: its time derivative is paired
with the SAME rough evolution, and compact Green testing retains all errors. -/
namespace YangMillsUniqueness.Geometry.MetricCutoffEnergyIntegrands
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric MetricOneFormCompactGreen
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

theorem cutoff_integral_eq (U : Set Domain) (hU : MeasurableSet U) (φ f : Domain → ℝ)
    (hφU : tsupport φ⊆U) :
    (∫ x,φ x^2*f x ∂domainMeasure U)=∫ x,φ x^2*f x := by
  change (∫ x in U,φ x^2*f x)=_
  rw [←integral_indicator hU]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    by_cases hx : x∈U
    · exact indicator_of_mem hx _
    · have hz : φ x=0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hφU h))
      simp only [indicator_of_notMem hx,hz,zero_pow (by norm_num : 2≠0),zero_mul])

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M)

theorem oneDensity_smoothOn {U : Set Domain} (hTarget : U⊆(chartAt Domain p).target)
    (P Q : Domain → Fin 4 → MatrixFiber rank)
    (hP : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun x => P x i) U)
    (hQ : ∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Q x j) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (oneDensity p P Q) U :=
  ((SmoothMetricFluxCoefficients.density_smooth p).mono hTarget).mul
    (ContDiffOn.sum (fun i _ => ContDiffOn.sum (fun j _ =>
      ((SmoothMetricFluxCoefficients.inverse_smooth (metric p) (metric_smooth_entry p)
        (fun _x hx => (metric_posDef p hx).det_pos.ne') i j).mono hTarget).mul ((hP i).inner ℝ (hQ j)))))

theorem cutoff_pair_integrable {U : Set Domain} (hU : IsOpen U)
    (hTarget : U⊆(chartAt Domain p).target) (P Q : Domain → Fin 4 → MatrixFiber rank)
    (hP : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun x => P x i) U)
    (hQ : ∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Q x j) U)
    (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφs : HasCompactSupport φ) (hφU : tsupport φ⊆U) :
    Integrable (fun x => φ x^2*oneDensity p P Q x) volume := by
  obtain ⟨hf,hs⟩ := smooth_compact_of_local_zero hU hφs hφU
    ((hφ.pow 2).contDiffOn.mul (oneDensity_smoothOn p hTarget P Q hP hQ))
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx,zero_pow (by norm_num : 2≠0),zero_mul])
  exact hf.continuous.integrable_of_hasCompactSupport hs

theorem matrix_pair_sum3 (H : Matrix (Fin 4) (Fin 4) ℝ) (ρ : ℝ)
    (Q P R S : Fin 4 → MatrixFiber rank) :
    ρ*(∑ i : Fin 4,∑ j : Fin 4,H i j*inner ℝ (Q i) (P j+(2 : ℝ) • R j-S j))=
      ρ*(∑ i : Fin 4,∑ j : Fin 4,H i j*inner ℝ (Q i) (P j))+
      2*(ρ*(∑ i : Fin 4,∑ j : Fin 4,H i j*inner ℝ (Q i) (R j)))-
      ρ*(∑ i : Fin 4,∑ j : Fin 4,H i j*inner ℝ (Q i) (S j)) := by
  simp only [inner_add_right,inner_sub_right,real_inner_smul_right,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem oneDensity_sum3 (Q P R S : Domain → Fin 4 → MatrixFiber rank) (x : Domain) :
    oneDensity p Q (fun y j => P y j+(2 : ℝ) • R y j-S y j) x=
      oneDensity p Q P x+2*oneDensity p Q R x-oneDensity p Q S x :=
  matrix_pair_sum3 ((metric p x)⁻¹) (ChartMetricGram.density (metric p) x) (Q x) (P x) (R x) (S x)

theorem reaction_smoothOn {U : Set Domain} (hU : IsOpen U)
    (hTarget : U⊆(chartAt Domain p).target) (A P : MatrixConnection rank)
    (hA : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A x i) U)
    (hP : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun x => P x i) U) (j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => JointSmoothMetricCodifferentialTime.reaction (metric p) P
      (fun y a b => CoordinateCurvature.curvature A y a b) x j) U := by
  rw [hU.contDiffOn_iff]
  intro x hx
  have ht := (chartAt Domain p).open_target.mem_nhds (hTarget hx)
  exact ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun k _ =>
    ((SmoothMetricFluxCoefficients.inverse_smooth (metric p) (metric_smooth_entry p)
      (fun _y hy => (metric_posDef p hy).det_pos.ne') i k).contDiffAt ht).smul
        (MetricCurvatureNoether.bracket_smoothAt ((hP i).contDiffAt (hU.mem_nhds hx))
          (MetricCurvatureNoether.curvature_smoothAt A
            (fun a => (hA a).contDiffAt (hU.mem_nhds hx)) k j))))

theorem background_smoothOn {U : Set Domain} (hTarget : U⊆(chartAt Domain p).target)
    (P : MatrixConnection rank) (hP : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun x => P x i) U) (j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => MetricOneFormWeitzenbock.backgroundAction p P x j) U := by
  have he : (fun x => MetricOneFormWeitzenbock.backgroundAction p P x j)=
      fun x => ∑ a : Fin 4,MetricOneFormBackgroundEstimate.coefficient p j a x • P x a := by
    funext x
    rw [←MetricOneFormBackgroundEstimate.field_source_apply p P x j]
    rfl
  rw [he]
  exact ContDiffOn.sum (fun a _ => ((MetricOneFormBackgroundEstimate.coefficient_smooth p j a).mono hTarget).smul (hP a))

theorem density_pair_eq (A V P Q : MatrixConnection rank) (φ : Domain → ℝ)
    (x : Domain) (hx : x∈(chartAt Domain p).target)
    (hA : ∀ a : Fin 4,A x a=P x a) (hV : ∀ b : Fin 4,V x b=Q x b) :
    φ x^2*RiemannianChartVolume.density p x*
      (∑ a : Fin 4,∑ b : Fin 4,(metric p x)⁻¹ a b*inner ℝ (A x a) (V x b))=
      φ x^2*oneDensity p Q P x := by
  calc
    _ = φ x^2*(RiemannianChartVolume.density p x*
        (∑ a : Fin 4,∑ b : Fin 4,(metric p x)⁻¹ a b*inner ℝ (P x a) (Q x b))) := by
      simp_rw [hA,hV]
      ring
    _ = φ x^2*oneDensity p P Q x := congrArg (fun z : ℝ => φ x^2*z)
      (oneDensity_eq_riemannian p P Q hx).symm
    _ = _ := congrArg (fun z : ℝ => φ x^2*z) (oneDensity_symm p P Q hx)

end
end YangMillsUniqueness.Geometry.MetricCutoffEnergyIntegrands

namespace YangMillsUniqueness.Geometry.FixedRoughSmoothCutoffEnergyIdentity
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open JointSmoothCurvatureTimeVariation JointSmoothMetricCodifferentialTime
open MetricOneFormWeitzenbock MetricOneFormCompactGreen MetricCutoffEnergyIntegrands
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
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
  (hw : WeakGradient (CompactBundleCover.patches i).U S D)
  (hLie : ∀ t∈Ioo 0 T,∀ x∈V,∀ j,B t x j∈G.lie)
  (hImage : ∀ t∈Ioo 0 T,MetricRoughGaugeLocalEquation.localConnection G c i S D hG
    (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)) =ᵐ[
      domainMeasure (CompactBundleCover.patches i).U] SmoothConnectionGauge.valueField (B t))
  (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
  (hφs : HasCompactSupport φ) (hφU : tsupport φ⊆(CompactBundleCover.patches i).U)
local notation "s" => CompactBundleCover.patches (rank := rank) (M := M) (E := CocycleCanonicalFrames.Ambient G c) i
local notation "p" => CompactBundleCover.centers (rank := rank) (M := M) (E := CocycleCanonicalFrames.Ambient G c) i
local notation "g" => metric p
local notation "Eφ" => JointSmoothMetricCutoffVelocityEnergy.energy hV B hB s hKV φ hφ.continuous.continuousOn

include hV hKV hB hw hLie hImage in
theorem rough_pair_ae (hT : 0<T) {t : ℝ} (ht : t∈Ioo 0 T) :
    (fun x => φ x^2*RiemannianChartVolume.density p x*
      (∑ a : Fin 4,∑ b : Fin 4,(g x)⁻¹ a b*
        inner ℝ (JointSmoothMetricVelocityEnergy.accelerationField B t x a)
          (JointSmoothSourceVelocity.velocityField B t x b))) =ᵐ[domainMeasure (CompactBundleCover.patches i).U]
      fun x => φ x^2*oneDensity (rank := rank) (M := M) p (velocity B t)
        (fun y j => FixedRoughSmoothVelocityEvolution.roughRHSField (rank := rank) (M := M) G c i B t y j) x := by
  filter_upwards [ae_restrict_mem (s).open_patch.measurableSet] with x hx
  apply density_pair_eq (rank := rank) (M := M) p
    (fun y a => JointSmoothMetricVelocityEnergy.accelerationField B t y a)
    (fun y b => JointSmoothSourceVelocity.velocityField B t y b)
    (fun y a => FixedRoughSmoothVelocityEvolution.roughRHSField (rank := rank) (M := M) G c i B t y a)
    (velocity B t) φ x ((s).patch_target hx)
  · intro a
    exact FixedRoughSmoothVelocityEvolution.actual_accelerationField_eq_rough (rank := rank) (M := M)
      G c i S D hG u hV hKV B hB hw hLie hImage hT ht hx a
  · intro a
    exact JointSmoothMetricVelocityEnergy.velocityField_component_eq hV B hB ht
      (hKV ((s).patch_compact hx)) a

include hV hKV hB hw hLie hImage hφU in
theorem energy_hasDerivAt_rough (hT : 0<T) {t : ℝ} (ht : t∈Ioo 0 T) :
    HasDerivAt Eφ (2*∫ x,φ x^2*oneDensity p (velocity B t)
      (fun y j => FixedRoughSmoothVelocityEvolution.roughRHSField G c i B t y j) x) t := by
  have he := JointSmoothMetricCutoffVelocityEnergy.energy_hasDerivAt_integral hV B hB s hKV φ
    hφ.continuous.continuousOn ht
  rw [integral_congr_ae (rough_pair_ae G c i S D hG u hV hKV B hB hw hLie hImage φ hT ht),
    cutoff_integral_eq (s).U (s).open_patch.measurableSet φ _ hφU] at he
  exact he

include hImage in
theorem energy_integrable (hT : 0<T) : Integrable Eφ (volume.restrict (Icc 0 T)) :=
  JointSmoothMetricCutoffVelocityEnergy.energy_integrable hV B hB s hKV φ hφ.continuous.continuousOn
    (FixedRoughSmoothTimeVelocity.extendedSmoothVelocity_memLp G c i S D hG u hV hKV B hB hImage hT)

include hV hKV hB hw hLie hImage hφs hφU in
theorem energy_hasDerivAt_balance (hT : 0<T) {t : ℝ} (ht : t∈Ioo 0 T) :
    HasDerivAt Eφ
      (-2*(∫ x,φ x^2*gradientDensity p (B t) (velocity B t) x)-
        2*(∫ x,annularDensity p (B t) φ (velocity B t) x)+
        4*(∫ x,φ x^2*oneDensity p (velocity B t)
          (reaction g (velocity B t) (fun y a b => CoordinateCurvature.curvature (B t) y a b)) x)-
        2*(∫ x,φ x^2*oneDensity p (velocity B t) (backgroundAction p (velocity B t)) x)) t := by
  let P := velocity B t
  let R := reaction g P (fun y a b => CoordinateCurvature.curvature (B t) y a b)
  let C := backgroundAction p P
  have hA (a : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => B t y a) (s).U :=
    (JointSmoothSourceVelocity.spatial_smooth B hB ht a).mono (fun _ hy => hKV ((s).patch_compact hy))
  have hP (a : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => P y a) (s).U :=
    fun y hy => (FixedRoughSmoothVelocityEvolution.velocity_spatial_contDiffAt hV B hB ht
      (hKV ((s).patch_compact hy)) a).contDiffWithinAt
  have hR := reaction_smoothOn p (s).open_patch (s).patch_target (B t) P hA hP
  have hC := background_smoothOn p (s).patch_target P hP
  have hiT := cutoff_rough_integrable p (s).open_patch (s).patch_target (B t) P hA hP φ hφ hφs hφU
  have hiR := cutoff_pair_integrable p (s).open_patch (s).patch_target P R hP hR φ hφ hφs hφU
  have hiC := cutoff_pair_integrable p (s).open_patch (s).patch_target P C hP hC φ hφ hφs hφU
  have hGreen := cutoff_rough_green_split p (s).open_patch (s).patch_target (B t) P hA hP φ hφ hφs hφU
    (fun y hy a => G.lie_skew (hLie t ht y (hKV ((s).patch_compact hy)) a))
  have hs (x : Domain) :
      φ x^2*oneDensity p P (fun y j => FixedRoughSmoothVelocityEvolution.roughRHSField G c i B t y j) x=
        φ x^2*oneDensity p P (roughTrace p (B t) P) x+
          2*(φ x^2*oneDensity p P R x)-φ x^2*oneDensity p P C x := by
    change φ x^2*oneDensity p P (fun y j => roughTrace p (B t) P y j+(2 : ℝ) • R y j-C y j) x=_
    rw [oneDensity_sum3]
    ring
  have he := energy_hasDerivAt_rough G c i S D hG u hV hKV B hB hw hLie hImage φ hφ hφU hT ht
  rw [integral_congr_ae (Eventually.of_forall hs)] at he
  have hsplit : (∫ x,φ x^2*oneDensity p P (roughTrace p (B t) P) x+
      2*(φ x^2*oneDensity p P R x)-φ x^2*oneDensity p P C x)=
      (∫ x,φ x^2*oneDensity p P (roughTrace p (B t) P) x)+
        2*(∫ x,φ x^2*oneDensity p P R x)-(∫ x,φ x^2*oneDensity p P C x) := by
    calc
      _ = (∫ x,φ x^2*oneDensity p P (roughTrace p (B t) P) x+
          2*(φ x^2*oneDensity p P R x))-(∫ x,φ x^2*oneDensity p P C x) :=
        integral_sub (hiT.add (hiR.const_mul 2)) hiC
      _ = _ := by
        rw [integral_add hiT (hiR.const_mul 2),integral_const_mul]
  rw [hsplit] at he
  convert he using 1
  dsimp only [P,R,C] at hGreen ⊢
  linarith

end
end YangMillsUniqueness.Geometry.FixedRoughSmoothCutoffEnergyIdentity
