import YangMillsUniqueness.Analysis.ConstructedChartOverlapL4
import YangMillsUniqueness.Analysis.JointLpNormMeasurability
import YangMillsUniqueness.Comparison.WeightedOverlap

/-! The actual four-gauge endpoint has measurable scalar L4 norm and
its genuine source-energy bound supplies weighted product integration. -/
namespace YangMillsUniqueness.ConstructedChartOverlapEndpointTime
noncomputable section
open MeasureTheory Geometry Spatial Set Filter Metric
open WeakCoulombAlignment HilbertCurvature NonlinearChartMeasure ConstructedChartOverlap
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞)≤4) := ⟨by norm_num⟩

private theorem subtype_joint {H : Type*} [TopologicalSpace H] {T : ℝ}
    (f : ℝ→Domain→H) (hf : StronglyMeasurable (Function.uncurry f)) :
    StronglyMeasurable (fun p : Icc (0 : ℝ) T×Domain=>f p.1 p.2) := by
  have hm : Measurable (fun p : Icc (0 : ℝ) T×Domain=>((p.1 : ℝ),p.2)) :=
    measurable_subtype_coe.prodMap measurable_id
  exact hf.comp_measurable hm

variable (R : Region) {rank : ℕ} {c : Fin 2 → Domain} {r : Fin 2 → ℝ}
  {T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0 < T}
  (hw : ∀ i, (R.localWindow i).image ⊆ ball (c i) (r i))
  {A : ∀ _ i : Fin 2, C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 (domainMeasure (ball (c i) (r i))))}
  {F : ∀ _ i : Fin 2, C(Icc (0 : ℝ) T, Lp (TensorFiber rank) 2 (domainMeasure (ball (c i) (r i))))}
  {S₀ : ∀ i : Fin 2, Lp (MatrixFiber rank) 2 (domainMeasure (ball (c i) (r i)))}
  {W : ∀ _ i : Fin 2, Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball (c i) (r i)))) 2 (volume : Measure ℝ)}
  (O : ∀ k i, ConstructedCoulombTemporal.Output G (c i) (r i) T ρ hT (A k i) (F k i) (S₀ i) (W k i))

variable (K : Domain→MatrixFiber rank) (hKm : StronglyMeasurable K)
  (hKG : ∀ᵐ x ∂domainMeasure R.U,K x∈G.carrier)
local instance finite_region : IsFiniteMeasure (domainMeasure R.U) := (R.localWindow 0).source_finite

def family : Icc (0 : ℝ) T→Lp (MatrixFiber rank) 4 (domainMeasure R.U) :=
  ConstructedChartOverlapL4.endpoint R hw O K hKm hKG
local notation "endpoint" => family R hw O K hKm hKG

theorem family_ae (t : Icc (0 : ℝ) T) : endpoint t =ᵐ[domainMeasure R.U] discrepancy R O K t :=
  ConstructedChartOverlapL4.endpoint_ae R hw O K hKm hKG t

include hKm in
omit hw hKG in
private theorem discrepancy_subtype_joint :
    StronglyMeasurable (fun p : Icc (0 : ℝ) T×Domain=>discrepancy R O K p.1 p.2) := by
  exact subtype_joint (discrepancy R O K) (discrepancy_joint R O K hKm)

theorem norm_measurable : Measurable (fun t : Icc (0 : ℝ) T=>‖endpoint t‖) := by
  exact JointLpNormMeasurability.measurable_norm (E := MatrixFiber rank) (p := 4)
    (domainMeasure R.U) (by norm_num) (by norm_num) endpoint
    (fun t x=>discrepancy R O K t x) (discrepancy_subtype_joint R O K hKm)
    (family_ae R hw O K hKm hKG)

def energy (t : ℝ) : ℝ := ‖endpoint (projIcc 0 T hT.le t)‖^2

theorem energy_measurable : Measurable (energy R hw O K hKm hKG) :=
  ((norm_measurable R hw O K hKm hKG).comp
    (continuous_projIcc (a := (0 : ℝ)) (b := T) (h := hT.le)).measurable).pow_const 2

omit K hKm hKG in
def source (t : ℝ) : ℝ :=
  NonlinearChartLp.pullBound (R.localWindow 0) 4^2*‖ConstructedChartOverlapL4.sourceDifference O 0 t‖^2+
    NonlinearChartLp.pullBound (R.localWindow 1) 4^2*‖ConstructedChartOverlapL4.sourceDifference O 1 t‖^2

omit K hKm hKG in
theorem source_nonneg (t : ℝ) : 0≤source R O t := by unfold source; positivity

omit K hKm hKG in
theorem source_integrable : IntegrableOn (source R O) (Icc 0 T) volume := by
  have h0 := (ConstructedChartOverlapL4.sourceDifference_memLp O 0).integrable_norm_pow (by decide : 2≠0)
  have h1 := (ConstructedChartOverlapL4.sourceDifference_memLp O 1).integrable_norm_pow (by decide : 2≠0)
  exact (h0.const_mul _).add (h1.const_mul _)

theorem energy_le_source {t : ℝ} (ht : t∈Icc 0 T) :
    energy R hw O K hKm hKG t≤8*t*∫ s in Icc 0 t,source R O s := by
  simpa only [energy,family,source,projIcc_of_mem hT.le ht] using
    ConstructedChartOverlapL4.norm_endpoint_sq_le_source R hw O K hKm hKG ⟨t,ht⟩

theorem weighted_integral_le {Λ : ℝ→ℝ} {τ t : ℝ} (hτ : τ∈Icc 0 T) (ht : t∈Icc 0 τ)
    (hΛ : ∀ s∈Icc 0 τ,0≤Λ s) (hΛm : AEStronglyMeasurable Λ (volume.restrict (Icc 0 τ)))
    (hweighted : IntegrableOn (fun s=>s*Λ s) (Icc 0 τ) volume) :
    IntegrableOn (fun s=>Λ s*energy R hw O K hKm hKG s) (Icc 0 t) volume ∧
      (∫ s in Icc 0 t,Λ s*energy R hw O K hKm hKG s)≤
        8*(∫ s in Icc 0 t,source R O s)*(∫ s in Icc 0 t,s*Λ s) :=
  Comparison.weighted_overlap_integral_le ht (by norm_num)
    (fun s _=>source_nonneg R O s) hΛ (fun _ _=>sq_nonneg _)
    ((source_integrable R O).mono_set (Icc_subset_Icc_right hτ.2)) hweighted hΛm
    (energy_measurable R hw O K hKm hKG).aestronglyMeasurable
    (fun s hs=>energy_le_source R hw O K hKm hKG ⟨hs.1,hs.2.trans hτ.2⟩)

end
end YangMillsUniqueness.ConstructedChartOverlapEndpointTime
