import YangMillsUniqueness.Geometry.JointSmoothMetricCutoffVelocityEnergy
import YangMillsUniqueness.Geometry.MetricOneFormBackgroundEstimate
import YangMillsUniqueness.Geometry.MetricOneFormCompactGreen

/-! Actual native L2 cutoff background pairing, its global scalar integral,
and the same localized metric energy. No source PDE is assumed. -/
namespace YangMillsUniqueness.Geometry.MetricCutoffBackgroundEnergy
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric Filter Gauge
open WeakCoulombAlignment ManifoldTangentMetric MetricOneFormWeitzenbock
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p) (φ : Domain → ℝ)
  (hφ : ContinuousOn φ (chartAt Domain p).target)
local notation "μ" => domainMeasure s.U
local notation "weight" => JointSmoothMetricCutoffVelocityEnergy.weight (rank := rank) s φ hφ

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem weight_ae (q : Lp (CoefficientFiber rank) 2 μ) :
    weight q =ᵐ[μ] fun x => φ x • q x :=
  CompactScalarGradient.multiply_ae s.window φ hφ 2 q

theorem native_pair_integrable (q r : Lp (CoefficientFiber rank) 2 μ) :
    Integrable (MetricPatchWeakPairing.oneIntegrand s q r) μ :=
  MetricPatchWeakPairing.one_integrable s q r

/-- Genuine CLM linearity, rather than an assumed cutoff commutation. -/
theorem background_weight (q : Lp (CoefficientFiber rank) 2 μ) :
    MetricOneFormBackgroundEstimate.multiplier p s (weight q)=
      weight (MetricOneFormBackgroundEstimate.multiplier p s q) := by
  apply Lp.ext
  filter_upwards [MetricOneFormBackgroundEstimate.multiplier_ae p s (weight q),
    weight_ae s φ hφ q,weight_ae s φ hφ (MetricOneFormBackgroundEstimate.multiplier p s q),
    MetricOneFormBackgroundEstimate.multiplier_ae p s q] with x hb hw hw' hb'
  rw [hb,hw,hw',hb',map_smul]

theorem background_source_ae (q : Lp (CoefficientFiber rank) 2 μ)
    (P : Domain → Fin 4 → MatrixFiber rank)
    (hq : q =ᵐ[μ] fun x => WithLp.toLp 2 (P x)) :
    MetricOneFormBackgroundEstimate.multiplier p s q =ᵐ[μ]
      fun x => WithLp.toLp 2 (backgroundAction p P x) := by
  filter_upwards [MetricOneFormBackgroundEstimate.multiplier_ae p s q,hq] with x hb hx
  rw [hb,hx]
  apply PiLp.ext
  intro i
  exact MetricOneFormBackgroundEstimate.field_source_apply p P x i

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
/-- Both factors are the same actual scalar-localized native L2 fields. -/
theorem pair_integrand_ae (q r : Lp (CoefficientFiber rank) 2 μ)
    (P Q : Domain → Fin 4 → MatrixFiber rank)
    (hq : q =ᵐ[μ] fun x => WithLp.toLp 2 (P x))
    (hr : r =ᵐ[μ] fun x => WithLp.toLp 2 (Q x)) :
    MetricPatchWeakPairing.oneIntegrand s (weight q) (weight r) =ᵐ[μ]
      fun x => φ x^2*MetricOneFormCompactGreen.oneDensity p P Q x := by
  filter_upwards [weight_ae s φ hφ q,weight_ae s φ hφ r,hq,hr,
    ae_restrict_mem s.open_patch.measurableSet] with x hw hw' hqx hrx hx
  unfold MetricPatchWeakPairing.oneIntegrand
  rw [hw,hw',hqx,hrx,
    MetricOneFormCompactGreen.oneDensity_eq_riemannian p P Q (s.patch_target hx)]
  exact JointSmoothMetricCutoffVelocityEnergy.scalar_pair ((metric p x)⁻¹)
    (RiemannianChartVolume.density p x) (φ x) (P x) (Q x)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem integrand_zero_off (hφU : tsupport φ⊆s.U)
    (P Q : Domain → Fin 4 → MatrixFiber rank) {x : Domain} (hx : x∉s.U) :
    φ x^2*MetricOneFormCompactGreen.oneDensity p P Q x=0 := by
  have hz : φ x=0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hφU h))
  rw [hz,zero_pow (by norm_num : 2≠0),zero_mul]

theorem pair_integrable_restrict (hφ0 : ContinuousOn φ (chartAt Domain p).target)
    (q r : Lp (CoefficientFiber rank) 2 (domainMeasure s.U))
    (P Q : Domain → Fin 4 → MatrixFiber rank)
    (hq : q =ᵐ[domainMeasure s.U] fun x => WithLp.toLp 2 (P x))
    (hr : r =ᵐ[domainMeasure s.U] fun x => WithLp.toLp 2 (Q x)) :
    Integrable (fun x => φ x^2*MetricOneFormCompactGreen.oneDensity p P Q x) (domainMeasure s.U) := by
  let qφ : Lp (CoefficientFiber rank) 2 (domainMeasure s.U) :=
    JointSmoothMetricCutoffVelocityEnergy.weight (rank := rank) s φ hφ0 q
  let rφ : Lp (CoefficientFiber rank) 2 (domainMeasure s.U) :=
    JointSmoothMetricCutoffVelocityEnergy.weight (rank := rank) s φ hφ0 r
  have hi : Integrable (MetricPatchWeakPairing.oneIntegrand s qφ rφ) (domainMeasure s.U) :=
    native_pair_integrable s qφ rφ
  have he := pair_integrand_ae s φ hφ0 q r P Q hq hr
  exact hi.congr he

theorem pair_integrable (hφ0 : ContinuousOn φ (chartAt Domain p).target) (hφU : tsupport φ⊆s.U)
    (q r : Lp (CoefficientFiber rank) 2 (domainMeasure s.U))
    (P Q : Domain → Fin 4 → MatrixFiber rank)
    (hq : q =ᵐ[domainMeasure s.U] fun x => WithLp.toLp 2 (P x))
    (hr : r =ᵐ[domainMeasure s.U] fun x => WithLp.toLp 2 (Q x)) :
    Integrable (fun x => φ x^2*MetricOneFormCompactGreen.oneDensity p P Q x) volume := by
  have hi : IntegrableOn (fun x => φ x^2*MetricOneFormCompactGreen.oneDensity p P Q x) s.U volume :=
    pair_integrable_restrict s φ hφ0 q r P Q hq hr
  exact hi.integrable_of_forall_notMem_eq_zero (fun x hx => integrand_zero_off s φ hφU P Q hx)

theorem pair_eq_global_integral (hφ0 : ContinuousOn φ (chartAt Domain p).target) (hφU : tsupport φ⊆s.U)
    (q r : Lp (CoefficientFiber rank) 2 (domainMeasure s.U))
    (P Q : Domain → Fin 4 → MatrixFiber rank)
    (hq : q =ᵐ[domainMeasure s.U] fun x => WithLp.toLp 2 (P x))
    (hr : r =ᵐ[domainMeasure s.U] fun x => WithLp.toLp 2 (Q x)) :
    MetricPatchWeakPairing.onePair s
      (JointSmoothMetricCutoffVelocityEnergy.weight s φ hφ0 q)
      (JointSmoothMetricCutoffVelocityEnergy.weight s φ hφ0 r)=
      ∫ x,φ x^2*MetricOneFormCompactGreen.oneDensity p P Q x := by
  calc
    _ = ∫ x,MetricPatchWeakPairing.oneIntegrand s
        (JointSmoothMetricCutoffVelocityEnergy.weight s φ hφ0 q)
        (JointSmoothMetricCutoffVelocityEnergy.weight s φ hφ0 r) x ∂domainMeasure s.U :=
      MetricPatchWeakPairing.one_eq_integral s _ _
    _ = ∫ x,φ x^2*MetricOneFormCompactGreen.oneDensity p P Q x ∂domainMeasure s.U :=
      integral_congr_ae (pair_integrand_ae s φ hφ0 q r P Q hq hr)
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => integrand_zero_off s φ hφU P Q hx)

theorem background_integrable (hφ0 : ContinuousOn φ (chartAt Domain p).target) (hφU : tsupport φ⊆s.U)
    (q : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) (P : Domain → Fin 4 → MatrixFiber rank)
    (hq : q =ᵐ[domainMeasure s.U] fun x => WithLp.toLp 2 (P x)) :
    Integrable (fun x => φ x^2*MetricOneFormCompactGreen.oneDensity p P (backgroundAction p P) x) volume := by
  have hb := background_source_ae s q P hq
  exact pair_integrable s φ hφ0 hφU q (MetricOneFormBackgroundEstimate.multiplier p s q)
    P (backgroundAction p P) hq hb

theorem background_pair_eq_global_integral
    (hφ0 : ContinuousOn φ (chartAt Domain p).target) (hφU : tsupport φ⊆s.U)
    (q : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) (P : Domain → Fin 4 → MatrixFiber rank)
    (hq : q =ᵐ[domainMeasure s.U] fun x => WithLp.toLp 2 (P x)) :
    MetricPatchWeakPairing.onePair s (JointSmoothMetricCutoffVelocityEnergy.weight s φ hφ0 q)
      (MetricOneFormBackgroundEstimate.multiplier p s (JointSmoothMetricCutoffVelocityEnergy.weight s φ hφ0 q))=
      ∫ x,φ x^2*MetricOneFormCompactGreen.oneDensity p P (backgroundAction p P) x := by
  rw [background_weight s φ hφ0 q]
  exact pair_eq_global_integral s φ hφ0 hφU q (MetricOneFormBackgroundEstimate.multiplier p s q)
    P (backgroundAction p P) hq (background_source_ae s q P hq)

theorem background_integral_abs_le_energy
    (hφ0 : ContinuousOn φ (chartAt Domain p).target) (hφU : tsupport φ⊆s.U)
    (q : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) (P : Domain → Fin 4 → MatrixFiber rank)
    (hq : q =ᵐ[domainMeasure s.U] fun x => WithLp.toLp 2 (P x)) :
    |∫ x,φ x^2*MetricOneFormCompactGreen.oneDensity p P (backgroundAction p P) x|≤
      MetricOneFormBackgroundEstimate.energyBound (rank := rank) p s*
        s.oneEnergy (JointSmoothMetricCutoffVelocityEnergy.weight s φ hφ0 q) := by
  rw [←background_pair_eq_global_integral s φ hφ0 hφU q P hq]
  exact MetricOneFormBackgroundEstimate.abs_pair_le_energy p s _

theorem energy_eq_global_integral
    (hφ0 : ContinuousOn φ (chartAt Domain p).target) (hφU : tsupport φ⊆s.U)
    (q : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) (P : Domain → Fin 4 → MatrixFiber rank)
    (hq : q =ᵐ[domainMeasure s.U] fun x => WithLp.toLp 2 (P x)) :
    s.oneEnergy (JointSmoothMetricCutoffVelocityEnergy.weight s φ hφ0 q)=
      ∫ x,φ x^2*MetricOneFormCompactGreen.oneDensity p P P x := by
  rw [←MetricPatchSymmetricForm.diagonal_eq_energy]
  exact pair_eq_global_integral s φ hφ0 hφU q q P P hq hq

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem energyBound_subdomain_eq {W : Set Domain} (hW : IsOpen W) (hWS : W⊆s.U) :
    MetricOneFormBackgroundEstimate.energyBound (rank := rank) p (MetricPatchSubdomain.patch s hW hWS)=
      MetricOneFormBackgroundEstimate.energyBound (rank := rank) p s := rfl

end
end YangMillsUniqueness.Geometry.MetricCutoffBackgroundEnergy
