import YangMillsUniqueness.Geometry.GeometricNativeCurvatureCoveredEnergy
import YangMillsUniqueness.Analysis.ConstructedGeneratorDifferenceFields

/-! The literal overlap generator source is controlled by the SAME
selected full native generator-gradient energy. Mean-zero critical
Sobolev and the actual source/selected outputs discharge the bound. -/
namespace YangMillsUniqueness.Geometry.GeometricSelectedOverlapGeneratorSource
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞)≤4) := ⟨by norm_num⟩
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

theorem gradientSum_nonneg (t : ℝ) : 0≤Gsum t :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem gradientSum_integrable : IntegrableOn Gsum (Icc 0 T) volume :=
  integrable_finsetSum Finset.univ (fun a (_ : a∈Finset.univ) =>
    GeometricFiniteHodgeEnergy.gradientEnergy_integrable G c u v hT cap (Subtype.val : J→M) selected a)

variable (a b : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)

theorem gradient_le_sum (t : ℝ) :
    ‖ConstructedGeneratorDifferenceFields.gradient (selected a).pair.left (selected a).pair.right t‖^2≤Gsum t :=
  Finset.single_le_sum (fun k (_ : k∈Finset.univ) =>
    sq_nonneg ‖ConstructedGeneratorDifferenceFields.gradient (selected k).pair.left (selected k).pair.right t‖)
    (Finset.mem_univ a)

variable (hne : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV
  (GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV a) b).Nonempty)
local notation "o" => GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV (selected a) b hne
local notation "flow" => GeometricSelectedCompactOverlap.flow G c u v
local notation "UL" => GeometricPointDataWeightedEnergy.outputs G c u v hT cap (selected b)
local notation "UR" => GeometricPointDataWeightedEnergy.outputs G c u v hT cap (selected a)

def source (t : ℝ) : ℝ := GeometricOpenOverlapTime.source G c o
  (selected b).ball.inside (selected a).ball.inside flow UL UR t

def pullWeight (k : Fin 2) : ℝ :=
  (NonlinearChartLp.pullBound ((GeometricCurvatureOverlapEnergy.region G c o).localWindow k) 4)^2

theorem source_eq (t : ℝ) : source G c u v hT cap hcap orbitU orbitV a b hne t=
    pullWeight G c u v hT cap hcap orbitU orbitV a b hne 0*
      ‖ConstructedGeneratorDifferenceFields.critical (selected b).pair.left (selected b).pair.right t‖^2+
    pullWeight G c u v hT cap hcap orbitU orbitV a b hne 1*
      ‖ConstructedGeneratorDifferenceFields.critical (selected a).pair.left (selected a).pair.right t‖^2 := rfl

def constant : ℝ := (17*(SmoothBallSobolev.smoothConstant : ℝ))^2*
  (pullWeight G c u v hT cap hcap orbitU orbitV a b hne 0+
    pullWeight G c u v hT cap hcap orbitU orbitV a b hne 1)

theorem constant_nonneg : 0≤constant G c u v hT cap hcap orbitU orbitV a b hne := by
  unfold constant pullWeight
  positivity

theorem source_nonneg (t : ℝ) : 0≤source G c u v hT cap hcap orbitU orbitV a b hne t := by
  rw [source_eq]
  unfold pullWeight
  positivity

theorem source_le_gradientSum_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    source G c u v hT cap hcap orbitU orbitV a b hne t≤
      constant G c u v hT cap hcap orbitU orbitV a b hne*Gsum t := by
  have hL : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      ‖ConstructedGeneratorDifferenceFields.critical (selected b).pair.left (selected b).pair.right t‖≤
        (17*(SmoothBallSobolev.smoothConstant : ℝ))*
          ‖ConstructedGeneratorDifferenceFields.gradient (selected b).pair.left (selected b).pair.right t‖ := by
    rw [←restrict_Ioo_eq_restrict_Icc]
    exact ConstructedGeneratorDifferenceFields.critical_bound (selected b).pair.left (selected b).pair.right (selected b).ball.positive
  have hR : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      ‖ConstructedGeneratorDifferenceFields.critical (selected a).pair.left (selected a).pair.right t‖≤
        (17*(SmoothBallSobolev.smoothConstant : ℝ))*
          ‖ConstructedGeneratorDifferenceFields.gradient (selected a).pair.left (selected a).pair.right t‖ := by
    rw [←restrict_Ioo_eq_restrict_Icc]
    exact ConstructedGeneratorDifferenceFields.critical_bound (selected a).pair.left (selected a).pair.right (selected a).ball.positive
  filter_upwards [hL,hR] with t hl hr
  have hl2 := pow_le_pow_left₀ (norm_nonneg _) hl 2
  have hr2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
  rw [mul_pow] at hl2 hr2
  have wl : 0≤pullWeight G c u v hT cap hcap orbitU orbitV a b hne 0 := sq_nonneg _
  have wr : 0≤pullWeight G c u v hT cap hcap orbitU orbitV a b hne 1 := sq_nonneg _
  have kb : 0≤(17*(SmoothBallSobolev.smoothConstant : ℝ))^2 := sq_nonneg _
  rw [source_eq]
  calc
    _ ≤ pullWeight G c u v hT cap hcap orbitU orbitV a b hne 0*
          ((17*(SmoothBallSobolev.smoothConstant : ℝ))^2*
            ‖ConstructedGeneratorDifferenceFields.gradient (selected b).pair.left (selected b).pair.right t‖^2)+
        pullWeight G c u v hT cap hcap orbitU orbitV a b hne 1*
          ((17*(SmoothBallSobolev.smoothConstant : ℝ))^2*
            ‖ConstructedGeneratorDifferenceFields.gradient (selected a).pair.left (selected a).pair.right t‖^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hl2 wl) (mul_le_mul_of_nonneg_left hr2 wr)
    _ ≤ pullWeight G c u v hT cap hcap orbitU orbitV a b hne 0*((17*(SmoothBallSobolev.smoothConstant : ℝ))^2*Gsum t)+
        pullWeight G c u v hT cap hcap orbitU orbitV a b hne 1*((17*(SmoothBallSobolev.smoothConstant : ℝ))^2*Gsum t) :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (gradient_le_sum G c u v hT cap hcap orbitU orbitV b t) kb) wl)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (gradient_le_sum G c u v hT cap hcap orbitU orbitV a t) kb) wr)
    _ = _ := by unfold constant;ring

theorem source_integral_le {t : ℝ} (ht : t∈Icc 0 T) :
    (∫ s in Icc 0 t,source G c u v hT cap hcap orbitU orbitV a b hne s)≤
      constant G c u v hT cap hcap orbitU orbitV a b hne*(∫ s in Icc 0 t,Gsum s) := by
  have hsub : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc_right ht.2
  have hp := (GeometricOpenOverlapTime.source_integrable G c o
    (selected b).ball.inside (selected a).ball.inside flow UL UR).mono_set hsub
  have hg := (gradientSum_integrable G c u v hT cap hcap orbitU orbitV).mono_set hsub
  have he := integral_mono_ae hp (hg.const_mul (constant G c u v hT cap hcap orbitU orbitV a b hne))
    (ae_mono (Measure.restrict_mono hsub le_rfl) (source_le_gradientSum_ae G c u v hT cap hcap orbitU orbitV a b hne))
  rwa [integral_const_mul] at he

end
end YangMillsUniqueness.Geometry.GeometricSelectedOverlapGeneratorSource
