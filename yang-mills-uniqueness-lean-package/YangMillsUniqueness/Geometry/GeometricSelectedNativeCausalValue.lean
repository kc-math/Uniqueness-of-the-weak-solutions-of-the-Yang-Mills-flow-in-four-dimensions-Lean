import YangMillsUniqueness.Geometry.GeometricSelectedDerivativeEndpointCausal
import YangMillsUniqueness.Geometry.GeometricNativeCurvatureCoveredTime

/-! The actual unweighted full-native curvature value error retains
the SAME current-time generator-gradient history. All coefficients and
their integrability follow from the original constructed fields. -/
namespace YangMillsUniqueness.Geometry.GeometricSelectedNativeCausalValue
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

private theorem scalar_bound {t w L E P C H : ℝ}
    (ht : 0≤t) (hw : 0≤w) (hL : 0≤L) (hE : E≤8*t*P) (hP : P≤C*H) :
    w*(8*(L*E))≤(64*w*C*(t*L))*H := by
  have hp := hE.trans (mul_le_mul_of_nonneg_left hP (mul_nonneg (by norm_num) ht))
  have hm := mul_le_mul_of_nonneg_left hp (mul_nonneg (mul_nonneg hw (by norm_num : (0 : ℝ)≤8)) hL)
  nlinarith only [hm]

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
local notation "flow" => GeometricSelectedCompactOverlap.flow G c u v
local notation "OF" => GeometricPointDataWeightedEnergy.orbits G c u v orbitU orbitV
local notation "H" => GeometricSelectedDerivativeEndpointCausal.history G c u v hT cap hcap orbitU orbitV
variable (a : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)

def pieceCoefficient (b : J) (t : ℝ) : ℝ :=
  if h : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV (selected a) b).Nonempty then
    64*GeometricNativeCurvatureCoveredEnergy.inverseWeight G c u v hT cap hcap orbitU orbitV (selected a) b h*
      GeometricSelectedOverlapGeneratorSource.constant G c u v hT cap hcap orbitU orbitV a b h*
        (t*GeometricWeightedCurvatureOverlapTime.curvatureCoefficient G c
          (GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV (selected a) b h)
          (selected b).ball.inside
          (GeometricNativeOverlapWindow.left_image_subset G c u v hT cap hcap orbitU orbitV (selected a) b h)
          flow (GeometricPointDataWeightedEnergy.outputs G c u v hT cap (selected b)) OF (selected b).ball.positive t)
  else 0

def coefficient (t : ℝ) : ℝ := ∑ b : J,pieceCoefficient G c u v hT cap hcap orbitU orbitV a b t

theorem pieceCoefficient_nonneg (b : J) {t : ℝ} (ht : 0≤t) :
    0≤pieceCoefficient G c u v hT cap hcap orbitU orbitV a b t := by
  by_cases h : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV (selected a) b).Nonempty
  · rw [pieceCoefficient,dite_eq_left h]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num)
        (GeometricNativeCurvatureCoveredEnergy.inverseWeight_nonneg G c u v hT cap hcap orbitU orbitV (selected a) b h))
        (GeometricSelectedOverlapGeneratorSource.constant_nonneg G c u v hT cap hcap orbitU orbitV a b h))
      (mul_nonneg ht (GeometricWeightedCurvatureOverlapTime.curvatureCoefficient_nonneg ..))
  · rw [pieceCoefficient,dite_eq_right h]

theorem coefficient_nonneg {t : ℝ} (ht : 0≤t) :
    0≤coefficient G c u v hT cap hcap orbitU orbitV a t :=
  Finset.sum_nonneg (fun b _=>pieceCoefficient_nonneg G c u v hT cap hcap orbitU orbitV a b ht)

theorem pieceError_le_causal (b : J) {t : ℝ} (ht : t∈Icc 0 T) :
    GeometricNativeCurvatureCoveredEnergy.pieceError G c u v hT cap hcap orbitU orbitV (selected a) b t≤
      pieceCoefficient G c u v hT cap hcap orbitU orbitV a b t*H t := by
  by_cases h : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV (selected a) b).Nonempty
  · simp only [GeometricNativeCurvatureCoveredEnergy.pieceError,pieceCoefficient,dite_eq_left h]
    unfold GeometricNativeCurvatureCoveredEnergy.overlapError GeometricPointDataWeightedEnergy.valueError
      GeometricWeightedCurvatureOverlapTime.valueError
    exact scalar_bound ht.1
      (GeometricNativeCurvatureCoveredEnergy.inverseWeight_nonneg G c u v hT cap hcap orbitU orbitV (selected a) b h)
      (GeometricWeightedCurvatureOverlapTime.curvatureCoefficient_nonneg G c
        (GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV (selected a) b h)
        (selected b).ball.inside
        (GeometricNativeOverlapWindow.left_image_subset G c u v hT cap hcap orbitU orbitV (selected a) b h)
        flow (GeometricPointDataWeightedEnergy.outputs G c u v hT cap (selected b)) OF (selected b).ball.positive t)
      (GeometricSelectedDerivativeEndpointCausal.endpointEnergy_le_source G c u v hT cap hcap orbitU orbitV a b h ht)
      (GeometricSelectedOverlapGeneratorSource.source_integral_le G c u v hT cap hcap orbitU orbitV a b h ht)
  · simp only [GeometricNativeCurvatureCoveredEnergy.pieceError,pieceCoefficient,dite_eq_right h,zero_mul,le_refl]

theorem error_le_causal {t : ℝ} (ht : t∈Icc 0 T) :
    GeometricNativeCurvatureCoveredEnergy.error G c u v hT cap hcap orbitU orbitV (selected a) t≤
      coefficient G c u v hT cap hcap orbitU orbitV a t*H t := by
  rw [GeometricNativeCurvatureCoveredEnergy.error,coefficient,Finset.sum_mul]
  exact Finset.sum_le_sum (fun b _=>pieceError_le_causal G c u v hT cap hcap orbitU orbitV a b ht)

theorem nativeEnergy_le_causal {t : ℝ} (ht : t∈Icc 0 T) :
    GeometricNativeCurvatureCoveredTime.nativeEnergy G c u v hT cap (selected a) t≤
      GeometricNativeCurvatureCoveredEnergy.constant G c u v hT cap hcap orbitU orbitV (selected a)*
        GeometricFiniteHodgeEnergy.selectedEnergy G c u v hT cap orbitU orbitV hcap t+
      coefficient G c u v hT cap hcap orbitU orbitV a t*H t :=
  (GeometricNativeCurvatureCoveredTime.nativeEnergy_le G c u v hT cap hcap orbitU orbitV (selected a) ht).trans
    (add_le_add_right (error_le_causal G c u v hT cap hcap orbitU orbitV a ht) _)

theorem pieceCoefficient_integrable (b : J) :
    IntegrableOn (pieceCoefficient G c u v hT cap hcap orbitU orbitV a b) (Icc 0 T) volume := by
  by_cases h : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV (selected a) b).Nonempty
  · unfold pieceCoefficient
    simp only [dite_eq_left h]
    exact (GeometricWeightedCurvatureOverlapTime.weighted_curvatureCoefficient_integrable G c
      (GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV (selected a) b h)
      (selected b).ball.inside
      (GeometricNativeOverlapWindow.left_image_subset G c u v hT cap hcap orbitU orbitV (selected a) b h)
      flow (GeometricPointDataWeightedEnergy.outputs G c u v hT cap (selected b)) OF (selected b).ball.positive le_rfl).const_mul _
  · have he : pieceCoefficient G c u v hT cap hcap orbitU orbitV a b=(fun _ : ℝ=>0) := by
      funext t
      exact dite_eq_right h
    rw [he]
    exact integrable_zero _ _ _

theorem coefficient_integrable :
    IntegrableOn (coefficient G c u v hT cap hcap orbitU orbitV a) (Icc 0 T) volume :=
  integrable_finsetSum Finset.univ (fun b _=>pieceCoefficient_integrable G c u v hT cap hcap orbitU orbitV a b)

theorem causalProduct_integrable :
    IntegrableOn (fun t=>coefficient G c u v hT cap hcap orbitU orbitV a t*H t) (Icc 0 T) volume :=
  (coefficient_integrable G c u v hT cap hcap orbitU orbitV a).mul_continuousOn
    (GeometricSelectedDerivativeEndpointCausal.history_continuousOn G c u v hT cap hcap orbitU orbitV) isCompact_Icc

theorem error_integral_le_causal {t : ℝ} (ht : t∈Icc 0 T) :
    (∫ s in Icc 0 t,GeometricNativeCurvatureCoveredEnergy.error G c u v hT cap hcap orbitU orbitV (selected a) s)≤
      ∫ s in Icc 0 t,coefficient G c u v hT cap hcap orbitU orbitV a s*H s :=
  integral_mono_ae
    (GeometricNativeCurvatureCoveredEnergy.error_integrable G c u v hT cap hcap orbitU orbitV (selected a) ht ⟨ht.1,le_rfl⟩)
    ((causalProduct_integrable G c u v hT cap hcap orbitU orbitV a).mono_set (Icc_subset_Icc_right ht.2))
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs=>error_le_causal G c u v hT cap hcap orbitU orbitV a
      (t := s) ⟨hs.1,hs.2.trans ht.2⟩)

end
end YangMillsUniqueness.Geometry.GeometricSelectedNativeCausalValue
