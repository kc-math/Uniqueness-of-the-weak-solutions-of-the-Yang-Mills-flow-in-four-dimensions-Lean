import YangMillsUniqueness.Analysis.L2ZeroExtension

/-! Almost-everywhere support, a uniform bound, and a closed linear
constraint are preserved by actual zero extension of L2 classes. -/

namespace YangMillsUniqueness.L2ZeroExtension
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    (μ : Measure X) (U : Set X) (hU : MeasurableSet U)

theorem support {K : Set X} (q : Lp H 2 (μ.restrict U))
    (hs : ∀ᵐ x ∂μ.restrict U, x ∉ K → q x = 0) :
    ∀ᵐ x ∂μ, x ∉ K → extend μ U hU q x = 0 := by
  have hs' : ∀ᵐ x ∂μ, x ∈ U → x ∉ K → q x = 0 := (ae_restrict_iff' hU).mp hs
  filter_upwards [extend_ae μ U hU q, hs'] with x hx hxs
  intro hxK
  rw [hx]
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem hxU q]
    exact hxs hxU hxK
  · exact indicator_of_notMem hxU q

theorem norm_le (q : Lp H 2 (μ.restrict U)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ.restrict U, ‖q x‖ ≤ C) :
    ∀ᵐ x ∂μ, ‖extend μ U hU q x‖ ≤ C := by
  have hb' : ∀ᵐ x ∂μ, x ∈ U → ‖q x‖ ≤ C := (ae_restrict_iff' hU).mp hb
  filter_upwards [extend_ae μ U hU q, hb'] with x hx hxb
  rw [hx]
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem hxU q]
    exact hxb hxU
  · simpa only [indicator_of_notMem hxU q, norm_zero] using hC

variable [NormedSpace ℝ H]

theorem submodule_mem (L : Submodule ℝ H) (q : Lp H 2 (μ.restrict U))
    (hL : ∀ᵐ x ∂μ.restrict U, q x ∈ L) :
    ∀ᵐ x ∂μ, extend μ U hU q x ∈ L := by
  have hL' : ∀ᵐ x ∂μ, x ∈ U → q x ∈ L := (ae_restrict_iff' hU).mp hL
  filter_upwards [extend_ae μ U hU q, hL'] with x hx hxl
  rw [hx]
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem hxU q]
    exact hxl hxU
  · rw [indicator_of_notMem hxU q]
    exact L.zero_mem

end
end YangMillsUniqueness.L2ZeroExtension
