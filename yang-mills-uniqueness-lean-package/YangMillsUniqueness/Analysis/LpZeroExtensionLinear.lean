import YangMillsUniqueness.Analysis.LpZeroExtension

/-! The SAME genuine zero extension is a real continuous linear map at
every Lp exponent at least one. Exact norm preservation proves its bound
and permits actual Bochner time-class transport. No derivative is extended. -/

namespace YangMillsUniqueness.LpZeroExtensionLinear
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [NormedSpace ℝ H]
  (μ : Measure X) (U : Set X) (hU : MeasurableSet U) (p : ℝ≥0∞) [Fact (1≤p)]

def linear : Lp H p (μ.restrict U) →ₗ[ℝ] Lp H p μ where
  toFun := LpZeroExtension.extend μ U hU p
  map_add' q z := by
    apply Lp.ext
    filter_upwards [LpZeroExtension.extend_ae μ U hU p (q+z),
      Lp.coeFn_add (LpZeroExtension.extend μ U hU p q) (LpZeroExtension.extend μ U hU p z),
      LpZeroExtension.extend_ae μ U hU p q,LpZeroExtension.extend_ae μ U hU p z,
      (ae_restrict_iff' hU).mp (Lp.coeFn_add q z)] with x he ha hq hz hs
    rw [he,ha]
    change U.indicator (q+z) x=LpZeroExtension.extend μ U hU p q x+LpZeroExtension.extend μ U hU p z x
    rw [hq,hz]
    by_cases hx : x∈U
    · rw [indicator_of_mem hx _,indicator_of_mem hx _,indicator_of_mem hx _,hs hx]
      rfl
    · simp only [indicator_of_notMem hx,zero_add]
  map_smul' c q := by
    apply Lp.ext
    filter_upwards [LpZeroExtension.extend_ae μ U hU p (c • q),
      Lp.coeFn_smul c (LpZeroExtension.extend μ U hU p q),LpZeroExtension.extend_ae μ U hU p q,
      (ae_restrict_iff' hU).mp (Lp.coeFn_smul c q)] with x he hs hq hc
    change LpZeroExtension.extend μ U hU p (c • q) x=(c • LpZeroExtension.extend μ U hU p q) x
    rw [he,hs]
    change U.indicator (c • q) x=c • LpZeroExtension.extend μ U hU p q x
    rw [hq]
    by_cases hx : x∈U
    · rw [indicator_of_mem hx _,indicator_of_mem hx _,hc hx]
      rfl
    · simp only [indicator_of_notMem hx,smul_zero]

def map : Lp H p (μ.restrict U) →L[ℝ] Lp H p μ :=
  (linear μ U hU p).mkContinuous 1 (fun q => by
    change ‖LpZeroExtension.extend μ U hU p q‖≤1*‖q‖
    rw [LpZeroExtension.norm_extend,one_mul])

theorem map_ae (q : Lp H p (μ.restrict U)) : map μ U hU p q =ᵐ[μ] U.indicator q :=
  LpZeroExtension.extend_ae μ U hU p q

theorem norm_map (q : Lp H p (μ.restrict U)) : ‖map μ U hU p q‖=‖q‖ :=
  LpZeroExtension.norm_extend μ U hU p q

theorem norm_map_le : ‖map (H := H) μ U hU p‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro q
  rw [norm_map,one_mul]

end
end YangMillsUniqueness.LpZeroExtensionLinear
