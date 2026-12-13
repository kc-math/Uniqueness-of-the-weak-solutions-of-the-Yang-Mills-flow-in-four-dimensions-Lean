import YangMillsUniqueness.Spatial.CovariantSquaredNormGNS

/-! Genuine source-local Kato--Sobolev estimates for arbitrary Hilbert
fibres. Both native classes are constructed from the same compact field
and its actual covariant rows. Skewness is needed only near its support. -/
namespace YangMillsUniqueness.Spatial.CovariantLocalKato
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment CovariantKatoSobolev
open scoped Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem eLpNorm_le_on (U : Set Domain) (X : Domain → E)
    (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (K : Domain → Fin 4 → E →L[ℝ] E)
    (hKs : ∀ x ∈ U, ∀ n v, inner ℝ v (K x n v) = 0)
    (hSupp : tsupport X ⊆ U) :
    eLpNorm X 4 volume ≤ scalarConstant * eLpNorm (rows X K) 2 volume := by
  classical
  let L : Domain → Fin 4 → E →L[ℝ] E := fun x n => if x ∈ U then K x n else 0
  have hL (x : Domain) (n : Fin 4) (v : E) : inner ℝ v (L x n v) = 0 := by
    by_cases hx : x ∈ U
    · simpa only [L, ite_eq_left hx] using hKs x hx n v
    · simp only [L, ite_eq_right hx, zero_apply, inner_zero_right]
  have he : rows X L = rows X K := by
    funext x
    by_cases hx : x ∈ U
    · simp only [rows, L, ite_eq_left hx]
    · have hz : X x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hSupp h))
      simp only [rows, L, ite_eq_right hx, hz, map_zero]
  simpa only [he] using eLpNorm_le_covariant X hX hc L hL

theorem norm_local_class_le (U W : Set Domain) (X : Domain → E)
    (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (K : Domain → Fin 4 → E →L[ℝ] E)
    (hKs : ∀ x ∈ U, ∀ n v, inner ℝ v (K x n v) = 0)
    (hSupp : tsupport X ⊆ U) (hW : tsupport X ⊆ W)
    (Xq : Lp E 4 (domainMeasure W))
    (Dq : Lp (PiLp 2 (fun _ : Fin 4 => E)) 2 (domainMeasure W))
    (hXq : Xq =ᵐ[domainMeasure W] X)
    (hDq : Dq =ᵐ[domainMeasure W] rows X K) :
    ‖Xq‖ ≤ (scalarConstant : ℝ) * ‖Dq‖ := by
  have hs : Function.support (rows X K) ⊆ W := by
    intro x hx
    by_contra hn
    exact hx (CovariantSquaredNormGNS.rows_zero_off X K (fun h => hn (hW h)))
  have hmK : AEStronglyMeasurable (rows X K) (volume.restrict (tsupport X)) :=
    ((Lp.aestronglyMeasurable Dq).congr hDq).mono_measure
      (Measure.restrict_mono_set volume hW)
  have hm := (aestronglyMeasurable_indicator_iff (isClosed_tsupport X).measurableSet).mpr hmK
  have heq : (tsupport X).indicator (rows X K) = rows X K := by
    funext x
    by_cases hx : x ∈ tsupport X
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,CovariantSquaredNormGNS.rows_zero_off X K hx]
  rw [heq] at hm
  have hr := eLpNorm_restrict_eq_of_support_subset
    (μ := (volume : Measure Domain)) (p := (2 : ℝ≥0∞)) hm hs
  have h := eLpNorm_le_on U X hX hc K hKs hSupp
  rw [←hr] at h
  have hl : eLpNorm Xq 4 (domainMeasure W) ≤ scalarConstant * eLpNorm Dq 2 (domainMeasure W) := by
    rw [eLpNorm_congr_ae hXq, eLpNorm_congr_ae hDq]
    exact (eLpNorm_restrict_le X 4 volume W).trans h
  have hf : (scalarConstant : ℝ≥0∞) * eLpNorm Dq 2 (domainMeasure W) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp Dq).eLpNorm_lt_top.ne
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, Lp.norm_def] using
    ENNReal.toReal_mono hf hl

variable {U : Set Domain} (hU : IsOpen U) (X : Domain → E)
  (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
  (K : Domain → Fin 4 → E →L[ℝ] E)
  (hKc : ∀ n, ContinuousOn (fun x => K x n) U) (hSupp : tsupport X ⊆ U)

include hU hX hc hKc hSupp in
theorem rows_memLp : MemLp (rows X K) 2 (volume : Measure Domain) :=
  (CovariantSquaredNormGNS.rows_continuous_on_support hU X hX K hKc hSupp).memLp_of_hasCompactSupport
    (rows_compact X hc K)

def valueFour (W : Set Domain) : Lp E 4 (domainMeasure W) :=
  ((hX.continuous.memLp_of_hasCompactSupport hc).restrict W).toLp X

def rowsTwo (W : Set Domain) : Lp (PiLp 2 (fun _ : Fin 4 => E)) 2 (domainMeasure W) :=
  ((rows_memLp hU X hX hc K hKc hSupp).restrict W).toLp (rows X K)

theorem valueFour_ae (W : Set Domain) : valueFour X hX hc W =ᵐ[domainMeasure W] X :=
  MemLp.coeFn_toLp _

theorem rowsTwo_ae (W : Set Domain) : rowsTwo hU X hX hc K hKc hSupp W =ᵐ[domainMeasure W] rows X K :=
  MemLp.coeFn_toLp _

include hU hX hc hKc hSupp in
theorem norm_valueFour_sq_le (hKs : ∀ x ∈ U, ∀ n v, inner ℝ v (K x n v) = 0)
    (W : Set Domain) (hW : tsupport X ⊆ W) :
    ‖valueFour X hX hc W‖ ^ 2 ≤ (scalarConstant : ℝ) ^ 2 *
      ‖rowsTwo hU X hX hc K hKc hSupp W‖ ^ 2 := by
  have h := norm_local_class_le U W X hX hc K hKs hSupp hW
    (valueFour X hX hc W) (rowsTwo hU X hX hc K hKc hSupp W)
    (valueFour_ae X hX hc W) (rowsTwo_ae hU X hX hc K hKc hSupp W)
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2

end
end YangMillsUniqueness.Spatial.CovariantLocalKato
