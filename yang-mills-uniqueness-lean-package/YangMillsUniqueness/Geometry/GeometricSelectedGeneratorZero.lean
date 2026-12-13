import YangMillsUniqueness.Geometry.GeometricSelectedDerivativeEndpointCausal

/-! Recovery of the actual selected, mean-zero temporal generators from
vanishing causal history.  The history equality is an explicit hypothesis;
this file supplies neither geometric comparison inequality. -/
namespace YangMillsUniqueness.Geometry.GeometricSelectedGeneratorZero
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (cap : Index G c→ℝ) (hcap : ∀ i,0<cap i)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
local notation "J" => GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV
local notation "selected" => GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV
local notation "Gsum" => GeometricFiniteHodgeEnergy.selectedGradientSum G c u v hT cap orbitU orbitV hcap
local notation "H" => GeometricSelectedDerivativeEndpointCausal.history G c u v hT cap hcap orbitU orbitV

theorem gradient_le_sum (a : J) (t : ℝ) :
    ‖ConstructedGeneratorDifferenceFields.gradient (selected a).pair.left (selected a).pair.right t‖^2≤Gsum t := by
  change _≤∑ b : J,‖ConstructedGeneratorDifferenceFields.gradient (selected b).pair.left (selected b).pair.right t‖^2
  exact Finset.single_le_sum
    (f := fun b : J=>‖ConstructedGeneratorDifferenceFields.gradient (selected b).pair.left (selected b).pair.right t‖^2)
    (fun b _=>sq_nonneg _) (Finset.mem_univ a)

theorem gradientSum_nonneg (t : ℝ) : 0≤Gsum t := by
  change 0≤∑ a : J,‖ConstructedGeneratorDifferenceFields.gradient (selected a).pair.left (selected a).pair.right t‖^2
  exact Finset.sum_nonneg (fun a _=>sq_nonneg _)

theorem gradientSum_integrable : IntegrableOn Gsum (Icc 0 T) volume :=
  integrable_finsetSum Finset.univ (fun a _=>
    GeometricFiniteHodgeEnergy.gradientEnergy_integrable G c u v hT cap (Subtype.val : J→M) selected a)

theorem gradientSum_eq_zero_of_history_zero {τ : ℝ} (hτT : τ≤T) (hH : H τ=0) :
    Gsum =ᵐ[volume.restrict (Icc 0 τ)] 0 := by
  apply (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (gradientSum_nonneg G c u v hT cap hcap orbitU orbitV))
    ((gradientSum_integrable G c u v hT cap hcap orbitU orbitV).mono_set
      (Icc_subset_Icc_right hτT))).mp
  exact hH

theorem gradient_eq_zero_of_history_zero (a : J) {τ : ℝ} (hτT : τ≤T) (hH : H τ=0) :
    ∀ᵐ t ∂volume.restrict (Icc 0 τ),
      ConstructedGeneratorDifferenceFields.gradient (selected a).pair.left (selected a).pair.right t=0 := by
  filter_upwards [gradientSum_eq_zero_of_history_zero G c u v hT cap hcap orbitU orbitV hτT hH] with t ht
  apply norm_eq_zero.mp
  have hb := gradient_le_sum G c u v hT cap hcap orbitU orbitV a t
  have hs : ‖ConstructedGeneratorDifferenceFields.gradient (selected a).pair.left (selected a).pair.right t‖^2=0 := by
    exact le_antisymm (by simpa only [ht,Pi.zero_apply] using hb) (sq_nonneg _)
  exact (sq_eq_zero_iff).mp hs

theorem critical_eq_zero_of_history_zero (a : J) {τ : ℝ} (hτT : τ≤T) (hH : H τ=0) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 τ),
      ConstructedGeneratorDifferenceFields.critical (selected a).pair.left (selected a).pair.right t=0 := by
  have hg := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
    (gradient_eq_zero_of_history_zero G c u v hT cap hcap orbitU orbitV a hτT hH)
  have hc := ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo_right hτT))
    (ConstructedGeneratorDifferenceFields.critical_bound (selected a).pair.left (selected a).pair.right
      (selected a).ball.positive)
  filter_upwards [hg,hc] with t hg hc
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa only [hg,norm_zero,mul_zero] using hc) (norm_nonneg _)

theorem sigma_eq_zero_of_history_zero (a : J) {τ : ℝ} (hτT : τ≤T) (hH : H τ=0) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 τ),
      ConstructedGeneratorDifferenceFields.sigma (selected a).pair.left (selected a).pair.right t=0 := by
  have hc := ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo_right hτT))
    (ConstructedGeneratorDifferenceFields.compatible (selected a).pair.left (selected a).pair.right)
  filter_upwards [critical_eq_zero_of_history_zero G c u v hT cap hcap orbitU orbitV a hτT hH,hc] with t hz hc
  apply Lp.ext
  filter_upwards [hc,
    Lp.coeFn_zero (MatrixFiber rank) 4 (domainMeasure
      (ball (chartAt Domain (CompactBundleCover.centers (selected a).ball.index) a.val) (selected a).ball.radius)),
    Lp.coeFn_zero (MatrixFiber rank) 2 (domainMeasure
      (ball (chartAt Domain (CompactBundleCover.centers (selected a).ball.index) a.val) (selected a).ball.radius))] with x hx h4 h2
  rw [hz] at hx
  exact hx.symm.trans (h4.trans h2.symm)

end
end YangMillsUniqueness.Geometry.GeometricSelectedGeneratorZero
