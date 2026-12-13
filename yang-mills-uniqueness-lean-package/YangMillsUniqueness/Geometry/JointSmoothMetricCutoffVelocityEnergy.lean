import YangMillsUniqueness.Geometry.JointSmoothMetricVelocityEnergyPrimitive
import YangMillsUniqueness.Spatial.CompactScalarGradient

/-! Actual fixed spatial localization of the SAME smooth-source velocity
and acceleration. Energy differentiation uses the localized L2 path. -/
namespace YangMillsUniqueness.Geometry.JointSmoothMetricCutoffVelocityEnergy
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric Filter Gauge
open WeakCoulombAlignment ManifoldTangentMetric JointSmoothMetricVelocityEnergy
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {T : ℝ} {V : Set Domain} (hV : IsOpen V)
  (B : ℝ → MatrixConnection rank)
  (hB : ∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain => B z.1 z.2 j) (Ioo 0 T×ˢV))
  {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p) (hKV : s.K⊆V)
  (φ : Domain → ℝ) (hφ : ContinuousOn φ (chartAt Domain p).target)
local notation "μ" => domainMeasure s.U

def weight : Lp (CoefficientFiber rank) 2 μ →L[ℝ] Lp (CoefficientFiber rank) 2 μ :=
  CompactScalarGradient.multiply s.window φ hφ 2

def path (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  weight s φ hφ (velocityPath hV B hB s hKV t)

def acceleration {t : ℝ} (ht : t∈Ioo 0 T) : Lp (CoefficientFiber rank) 2 μ :=
  weight s φ hφ (accelerationClass hV B hB s hKV ht)

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem path_ae {t : ℝ} (ht : t∈Ioo 0 T) :
    path hV B hB s hKV φ hφ t =ᵐ[μ] fun x => φ x • JointSmoothSourceVelocity.velocityField B t x := by
  filter_upwards [CompactScalarGradient.multiply_ae s.window φ hφ 2
    (velocityPath hV B hB s hKV t),velocityPath_ae hV B hB s hKV ht] with x hm hq
  exact hm.trans (congrArg (fun q : CoefficientFiber rank => φ x • q) hq)

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem acceleration_ae {t : ℝ} (ht : t∈Ioo 0 T) :
    acceleration hV B hB s hKV φ hφ ht =ᵐ[μ] fun x => φ x • accelerationField B t x := by
  filter_upwards [CompactScalarGradient.multiply_ae s.window φ hφ 2
    (accelerationClass hV B hB s hKV ht),accelerationClass_ae hV B hB s hKV ht] with x hm ha
  exact hm.trans (congrArg (fun q : CoefficientFiber rank => φ x • q) ha)

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem path_hasDerivAt {t : ℝ} (ht : t∈Ioo 0 T) :
    HasDerivAt (path hV B hB s hKV φ hφ) (acceleration hV B hB s hKV φ hφ ht) t :=
  (weight s φ hφ).hasFDerivAt.comp_hasDerivAt t (velocityPath_hasDerivAt hV B hB s hKV ht)

def energy (t : ℝ) : ℝ := s.oneEnergy (path hV B hB s hKV φ hφ t)

theorem energy_nonneg (t : ℝ) : 0≤energy hV B hB s hKV φ hφ t := by
  rw [energy,←MetricPatchSymmetricForm.diagonal_eq_energy]
  exact MetricPatchSymmetricForm.diagonal_nonneg s _

theorem energy_hasDerivAt {t : ℝ} (ht : t∈Ioo 0 T) :
    HasDerivAt (energy hV B hB s hKV φ hφ)
      (2*MetricPatchWeakPairing.onePair s (acceleration hV B hB s hKV φ hφ ht)
        (path hV B hB s hKV φ hφ t)) t := by
  have hq := path_hasDerivAt hV B hB s hKV φ hφ ht
  have ho := (MetricPatchWeakPairing.oneOperator s).hasFDerivAt.comp_hasDerivAt t hq
  have he := hq.inner ℝ ho
  convert he using 1
  · funext τ
    exact (MetricPatchSymmetricForm.diagonal_eq_energy s _).symm
  · change 2*MetricPatchWeakPairing.onePair s _ _ =
      MetricPatchWeakPairing.onePair s _ _+MetricPatchWeakPairing.onePair s _ _
    rw [MetricPatchSymmetricForm.onePair_symm s (path hV B hB s hKV φ hφ t)]
    ring

theorem scalar_pair (H : Matrix (Fin 4) (Fin 4) ℝ) (ρ c : ℝ)
    (P Q : Fin 4 → MatrixFiber rank) :
    ρ*(∑ i : Fin 4,∑ j : Fin 4,H i j*inner ℝ (c • P i) (c • Q j))=
      c^2*(ρ*(∑ i : Fin 4,∑ j : Fin 4,H i j*inner ℝ (P i) (Q j))) := by
  simp only [real_inner_smul_left,real_inner_smul_right,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem pair_integrand_ae {t : ℝ} (ht : t∈Ioo 0 T) :
    MetricPatchWeakPairing.oneIntegrand s (acceleration hV B hB s hKV φ hφ ht)
      (path hV B hB s hKV φ hφ t) =ᵐ[μ] fun x => φ x^2*RiemannianChartVolume.density p x*
        (∑ i : Fin 4,∑ j : Fin 4,(metric p x)⁻¹ i j*
          inner ℝ (accelerationField B t x i) (JointSmoothSourceVelocity.velocityField B t x j)) := by
  filter_upwards [acceleration_ae hV B hB s hKV φ hφ ht,path_ae hV B hB s hKV φ hφ ht] with x ha hq
  unfold MetricPatchWeakPairing.oneIntegrand
  rw [ha,hq]
  exact (scalar_pair ((metric p x)⁻¹) (RiemannianChartVolume.density p x) (φ x)
    (fun i => accelerationField B t x i) (fun j => JointSmoothSourceVelocity.velocityField B t x j)).trans
      (mul_assoc _ _ _).symm

theorem energy_hasDerivAt_integral {t : ℝ} (ht : t∈Ioo 0 T) :
    HasDerivAt (energy hV B hB s hKV φ hφ)
      (2*∫ x,φ x^2*RiemannianChartVolume.density p x*
        (∑ i : Fin 4,∑ j : Fin 4,(metric p x)⁻¹ i j*
          inner ℝ (accelerationField B t x i) (JointSmoothSourceVelocity.velocityField B t x j)) ∂μ) t := by
  have he := energy_hasDerivAt hV B hB s hKV φ hφ ht
  rw [MetricPatchWeakPairing.one_eq_integral,integral_congr_ae (pair_integrand_ae hV B hB s hKV φ hφ ht)] at he
  exact he

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem path_memLp {ν : Measure ℝ} (hq : MemLp (velocityPath hV B hB s hKV) 2 ν) :
    MemLp (path hV B hB s hKV φ hφ) 2 ν := (weight s φ hφ).comp_memLp' hq

theorem energy_integrable {ν : Measure ℝ} (hq : MemLp (velocityPath hV B hB s hKV) 2 ν) :
    Integrable (energy hV B hB s hKV φ hφ) ν :=
  JointSmoothMetricVelocityEnergy.oneEnergy_integrable s _ (path_memLp hV B hB s hKV φ hφ hq)

end
end YangMillsUniqueness.Geometry.JointSmoothMetricCutoffVelocityEnergy
