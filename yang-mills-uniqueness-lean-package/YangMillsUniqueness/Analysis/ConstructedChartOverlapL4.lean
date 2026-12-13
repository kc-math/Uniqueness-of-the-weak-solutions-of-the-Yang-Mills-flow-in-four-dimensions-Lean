import YangMillsUniqueness.Analysis.ConstructedChartOverlap
import YangMillsUniqueness.Analysis.WeakOverlapRepresentatives
import YangMillsUniqueness.Analysis.WeakTimeDerivativeRestriction
import YangMillsUniqueness.Analysis.JointLpRepresentative

/-!
# L4 overlap control for four actual gauges in different nonlinear charts

The endpoint and critical differences are actual L4 classes on the common
patch. Joint raw representatives are constructed, and change of variables
identifies them with the same pulled normalized generators. The weak
two-sided overlap estimate holds at every initial time, including zero.
-/

namespace YangMillsUniqueness.ConstructedChartOverlapL4
noncomputable section
open MeasureTheory Geometry Spatial Set Filter Metric
open WeakCoulombAlignment HilbertCurvature NonlinearChartMeasure ConstructedChartOverlap
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (R : Region) {rank : ℕ} {c : Fin 2 → Domain} {r : Fin 2 → ℝ}
  {T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0 < T}
  (hw : ∀ i, (R.localWindow i).image ⊆ ball (c i) (r i))
  {A : ∀ _ i : Fin 2, C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 (domainMeasure (ball (c i) (r i))))}
  {F : ∀ _ i : Fin 2, C(Icc (0 : ℝ) T, Lp (TensorFiber rank) 2 (domainMeasure (ball (c i) (r i))))}
  {S₀ : ∀ i : Fin 2, Lp (MatrixFiber rank) 2 (domainMeasure (ball (c i) (r i)))}
  {W : ∀ _ i : Fin 2, Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball (c i) (r i)))) 2 (volume : Measure ℝ)}
  (O : ∀ k i, ConstructedCoulombTemporal.Output G (c i) (r i) T ρ hT (A k i) (F k i) (S₀ i) (W k i))

def criticalDifference (i : Fin 2) (t : ℝ) : Lp (MatrixFiber rank) 4 (domainMeasure R.U) :=
  ConstructedGaugeChart.critical (R.localWindow i) (hw i) (O 0 i) t -
    ConstructedGaugeChart.critical (R.localWindow i) (hw i) (O 1 i) t

theorem criticalDifference_memLp (i : Fin 2) :
    MemLp (criticalDifference R hw O i) 2 (volume.restrict (Icc 0 T)) :=
  (ConstructedGaugeChart.critical_memLp (R.localWindow i) (hw i) (O 0 i)).sub
    (ConstructedGaugeChart.critical_memLp (R.localWindow i) (hw i) (O 1 i))

theorem norm_criticalDifference_le (i : Fin 2) (t : ℝ) :
    ‖criticalDifference R hw O i t‖ ≤ NonlinearChartLp.pullBound (R.localWindow i) 4 *
      ‖(O 0 i).temporal.critical t - (O 1 i).temporal.critical t‖ := by
  change ‖ConstructedGaugeChart.pullL (R.localWindow i) (hw i) 4 (by norm_num) ((O 0 i).temporal.critical t) -
    ConstructedGaugeChart.pullL (R.localWindow i) (hw i) 4 (by norm_num) ((O 1 i).temporal.critical t)‖ ≤ _
  rw [← map_sub]
  exact NonlinearChartRestriction.norm_pullFrom_le (R.localWindow i)
    (ConstructedGaugeChart.image_measure_le (R.localWindow i) (hw i)) 4 (by norm_num) _

def lifted (i : Fin 2) (t : ℝ) : Lp (MatrixFiber rank) 2 (domainMeasure R.U) :=
  FiniteMeasureLp.fourToTwo (domainMeasure R.U) (criticalDifference R hw O i t)

theorem lifted_stronglyMeasurable (i : Fin 2) : StronglyMeasurable (lifted R hw O i) :=
  (FiniteMeasureLp.fourToTwo (V := MatrixFiber rank) (domainMeasure R.U)).continuous.comp_stronglyMeasurable
    (((ConstructedGaugeChart.pullL (R.localWindow i) (hw i) 4 (by norm_num)).continuous.comp_stronglyMeasurable
      (Lp.stronglyMeasurable (O 0 i).temporal.critical)).sub
    ((ConstructedGaugeChart.pullL (R.localWindow i) (hw i) 4 (by norm_num)).continuous.comp_stronglyMeasurable
      (Lp.stronglyMeasurable (O 1 i).temporal.critical)))

def sigma (i : Fin 2) (t : ℝ) (x : Domain) : MatrixFiber rank :=
  JointLpRepresentative.raw (lifted_stronglyMeasurable R hw O i) t x

theorem sigma_joint (i : Fin 2) : StronglyMeasurable (Function.uncurry (sigma R hw O i)) :=
  JointLpRepresentative.stronglyMeasurable_raw (lifted_stronglyMeasurable R hw O i)

theorem sigma_ae (i : Fin 2) (t : ℝ) :
    criticalDifference R hw O i t =ᵐ[domainMeasure R.U] sigma R hw O i t :=
  ((JointLpRepresentative.raw_ae (lifted_stronglyMeasurable R hw O i) t).trans
    (FiniteMeasureLp.fourToTwo_ae (domainMeasure R.U) (criticalDifference R hw O i t))).symm

theorem ae_sigma_eq (i : Fin 2) : ∀ᵐ x ∂domainMeasure R.U,
    ∀ᵐ t ∂volume.restrict (Icc 0 T), sigma R hw O i t x = generatorDifference R O i t x := by
  have hset : MeasurableSet {p : ℝ × Domain |
      sigma R hw O i p.1 p.2 = generatorDifference R O i p.1 p.2} :=
    measurableSet_eq_fun (sigma_joint R hw O i).measurable (generatorDifference_joint R O i).measurable
  have ht : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂domainMeasure R.U,
      sigma R hw O i t x = generatorDifference R O i t x := by
    filter_upwards [ConstructedGaugeChart.critical_generator_ae (R.localWindow i) (hw i) (O 0 i),
      ConstructedGaugeChart.critical_generator_ae (R.localWindow i) (hw i) (O 1 i)] with t h0 h1
    filter_upwards [(sigma_ae R hw O i t).symm,
      Lp.coeFn_sub (ConstructedGaugeChart.critical (R.localWindow i) (hw i) (O 0 i) t)
        (ConstructedGaugeChart.critical (R.localWindow i) (hw i) (O 1 i) t), h0, h1] with x hs hd ha hb
    rw [hs]
    change (ConstructedGaugeChart.critical (R.localWindow i) (hw i) (O 0 i) t -
      ConstructedGaugeChart.critical (R.localWindow i) (hw i) (O 1 i) t) x = _
    rw [hd, Pi.sub_apply, ha, hb]
    rfl
  exact (Measure.ae_ae_comm hset).mp ht

variable (K : Domain → MatrixFiber rank) (hKm : StronglyMeasurable K)
  (hKG : ∀ᵐ x ∂domainMeasure R.U, K x ∈ G.carrier)

include hw hKm hKG in
theorem discrepancy_memLp (t : Icc (0 : ℝ) T) :
    MemLp (discrepancy R O K t) 4 (domainMeasure R.U) := by
  have hm : StronglyMeasurable (discrepancy R O K t) :=
    StronglyMeasurable.of_uncurry_left (f := discrepancy R O K) (x := (t : ℝ))
      (discrepancy_joint R O K hKm)
  apply MemLp.of_bound hm.aestronglyMeasurable (2 * ‖(1 : MatrixFiber rank)‖)
  filter_upwards [ae_overlap_orthogonal R hw O K hKG 0, ae_overlap_orthogonal R hw O K hKG 1] with x h0 h1
  have hn0 : ‖overlap R O K 0 t x‖ = ‖(1 : MatrixFiber rank)‖ := by
    simpa only [mul_one] using Gauge.norm_left_mul_orthogonal _ (1 : MatrixFiber rank) (h0 t).2
  have hn1 : ‖overlap R O K 1 t x‖ = ‖(1 : MatrixFiber rank)‖ := by
    simpa only [mul_one] using Gauge.norm_left_mul_orthogonal _ (1 : MatrixFiber rank) (h1 t).2
  change ‖overlap R O K 0 t x - overlap R O K 1 t x‖ ≤ _
  calc
    _ ≤ ‖overlap R O K 0 t x‖ + ‖overlap R O K 1 t x‖ := norm_sub_le _ _
    _ = _ := by rw [hn0, hn1]; ring

def endpoint (t : Icc (0 : ℝ) T) : Lp (MatrixFiber rank) 4 (domainMeasure R.U) :=
  (discrepancy_memLp R hw O K hKm hKG t).toLp (discrepancy R O K t)

theorem endpoint_ae (t : Icc (0 : ℝ) T) :
    endpoint R hw O K hKm hKG t =ᵐ[domainMeasure R.U] discrepancy R O K t :=
  (discrepancy_memLp R hw O K hKm hKG t).coeFn_toLp

theorem norm_endpoint_sq_le (τ : Icc (0 : ℝ) T) :
    ‖endpoint R hw O K hKm hKG τ‖ ^ 2 ≤
      8 * (τ : ℝ) * ∫ t in Icc 0 (τ : ℝ),
        (‖criticalDifference R hw O 0 t‖ ^ 2 + ‖criticalDifference R hw O 1 t‖ ^ 2) := by
  by_cases hτ0 : (τ : ℝ) = 0
  · have he : endpoint R hw O K hKm hKG τ = 0 := by
      apply Lp.ext
      filter_upwards [endpoint_ae R hw O K hKm hKG τ,
        Lp.coeFn_zero (E := MatrixFiber rank) (p := 4) (μ := domainMeasure R.U)] with x hx hz
      rw [hx, hτ0, discrepancy_initial]
      exact hz.symm
    rw [he, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), hτ0]
    simp
  have hτ : 0 < (τ : ℝ) := lt_of_le_of_ne τ.property.1 (Ne.symm hτ0)
  have hsub : Icc (0 : ℝ) (τ : ℝ) ⊆ Icc 0 T := Icc_subset_Icc_right τ.property.2
  have hμ : volume.restrict (Icc (0 : ℝ) (τ : ℝ)) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono_set volume hsub
  apply WeakOverlapRepresentatives.matrix_overlap_l4_sq_bound_of_weak_representatives hτ
    (endpoint R hw O K hKm hKG τ) (discrepancy R O K) (discrepancyVelocity R O K) (overlap R O K 1)
    (generator R O 0 0) (generator R O 0 1) (sigma R hw O 0) (sigma R hw O 1)
    (criticalDifference R hw O 0) (criticalDifference R hw O 1)
    ((criticalDifference_memLp R hw O 0).mono_measure hμ) ((criticalDifference_memLp R hw O 1).mono_measure hμ)
    (endpoint_ae R hw O K hKm hKG τ) (sigma_ae R hw O 0) (sigma_ae R hw O 1)
    (sigma_joint R hw O 0).aestronglyMeasurable (sigma_joint R hw O 1).aestronglyMeasurable
  · exact (ae_discrepancy_regular R hw O K).mono fun _ h => h.1.mono hsub
  · exact (ae_discrepancy_regular R hw O K).mono fun _ h => h.2.1.mono_measure hμ
  · exact (ae_discrepancy_regular R hw O K).mono fun _ h =>
      WeakTimeDerivativeRestriction.restrict hT τ.property h.1 h.2.1 h.2.2
  · filter_upwards [ae_overlap_orthogonal R hw O K hKG 1] with x hx
    exact (ae_restrict_mem measurableSet_Icc).mono (fun t ht => (hx ⟨t, hsub ht⟩).2)
  · filter_upwards [ae_overlap_orthogonal R hw O K hKG 1] with x hx
    exact (ae_restrict_mem measurableSet_Icc).mono (fun t ht => (hx ⟨t, hsub ht⟩).1)
  · exact (ConstructedGaugeChart.ae_generator_skew (R.localWindow 0) (hw 0) (O 0 0)).mono
      fun _ h => ae_mono hμ h
  · exact (ConstructedGaugeChart.ae_generator_skew (R.localWindow 1) (hw 1) (O 0 1)).mono
      fun _ h => ae_mono hμ h
  · filter_upwards [ae_discrepancy_equation R hw O K, ae_sigma_eq R hw O 0, ae_sigma_eq R hw O 1]
      with x ho hi hj
    have hoτ := ae_mono hμ ho
    have hiτ := ae_mono hμ hi
    have hjτ := ae_mono hμ hj
    filter_upwards [hoτ, hiτ, hjτ] with t hot hit hjt
    rw [hit, hjt]
    exact hot
  · exact Eventually.of_forall (discrepancy_initial R O K)

def sourceDifference (i : Fin 2) (t : ℝ) : Lp (MatrixFiber rank) 4 (domainMeasure (ball (c i) (r i))) :=
  (O 0 i).temporal.critical t - (O 1 i).temporal.critical t

theorem sourceDifference_memLp (i : Fin 2) :
    MemLp (sourceDifference O i) 2 (volume.restrict (Icc 0 T)) :=
  (Lp.memLp (O 0 i).temporal.critical).sub (Lp.memLp (O 1 i).temporal.critical)

/-- The overlap error is controlled by the actual generator differences
in their original, potentially different, chart balls. -/
theorem norm_endpoint_sq_le_source (τ : Icc (0 : ℝ) T) :
    ‖endpoint R hw O K hKm hKG τ‖ ^ 2 ≤ 8 * (τ : ℝ) * ∫ t in Icc 0 (τ : ℝ),
      (NonlinearChartLp.pullBound (R.localWindow 0) 4 ^ 2 * ‖sourceDifference O 0 t‖ ^ 2 +
        NonlinearChartLp.pullBound (R.localWindow 1) 4 ^ 2 * ‖sourceDifference O 1 t‖ ^ 2) := by
  have hμ : volume.restrict (Icc (0 : ℝ) (τ : ℝ)) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono_set volume (Icc_subset_Icc_right τ.property.2)
  have hc (i : Fin 2) : Integrable (fun t => ‖criticalDifference R hw O i t‖ ^ 2)
      (volume.restrict (Icc 0 (τ : ℝ))) :=
    ((criticalDifference_memLp R hw O i).mono_measure hμ).integrable_norm_pow (by decide : 2 ≠ 0)
  have hs (i : Fin 2) : Integrable (fun t => NonlinearChartLp.pullBound (R.localWindow i) 4 ^ 2 *
      ‖sourceDifference O i t‖ ^ 2) (volume.restrict (Icc 0 (τ : ℝ))) :=
    (((sourceDifference_memLp O i).mono_measure hμ).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul _
  have hb (i : Fin 2) (t : ℝ) : ‖criticalDifference R hw O i t‖ ^ 2 ≤
      NonlinearChartLp.pullBound (R.localWindow i) 4 ^ 2 * ‖sourceDifference O i t‖ ^ 2 := by
    calc
      _ ≤ (NonlinearChartLp.pullBound (R.localWindow i) 4 * ‖sourceDifference O i t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_criticalDifference_le R hw O i t) 2
      _ = _ := mul_pow _ _ _
  have hi := integral_mono_ae ((hc 0).add (hc 1)) ((hs 0).add (hs 1))
    (Eventually.of_forall fun t => add_le_add (hb 0 t) (hb 1 t))
  exact (norm_endpoint_sq_le R hw O K hKm hKG τ).trans
    (mul_le_mul_of_nonneg_left hi (mul_nonneg (by norm_num) τ.property.1))

end
end YangMillsUniqueness.ConstructedChartOverlapL4
