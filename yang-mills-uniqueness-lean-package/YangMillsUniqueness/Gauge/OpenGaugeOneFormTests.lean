import YangMillsUniqueness.Gauge.OpenGaugeTestData
import YangMillsUniqueness.Spatial.BoundedCompactOneFormApproximation

/-! A genuine W1,2 proper-group gauge pulls every compact smooth Lie
one-form test to actual bounded W1,2 Lie test data on an arbitrary open
finite-volume domain. Bounds and same-value L2/L-infinity realizations
are constructed, and compact support is retained. -/

namespace YangMillsUniqueness.Gauge.OpenGaugeOneFormTests
noncomputable section
open MeasureTheory Geometry Spatial Set Filter
open WeakCoulombAlignment
open scoped ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
variable {rank : ℕ} {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]

theorem exists_data (G : ClosedMatrixGroup rank) (hU : IsOpen U)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : WeakGradient U S D) (hG : ∀ᵐ x ∂domainMeasure U, S x ∈ G.carrier)
    (f : Domain → CoefficientFiber rank) (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun x => f x j))
    (hc : HasCompactSupport f) (hl : ∀ x j, f x j ∈ G.lie) :
    ∃ (C : ℝ) (q : Fin 4 → Lp (MatrixFiber rank) 2 (domainMeasure U))
      (E : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure U))
      (χ : Lp (CoefficientFiber rank) ∞ (domainMeasure U)),
      0 ≤ C ∧ (∀ j, WeakGradient U (q j) (E j)) ∧
      (∀ j, ∀ᵐ x ∂domainMeasure U, ‖q j x‖ ≤ C) ∧
      (∀ j, ∀ᵐ x ∂domainMeasure U, q j x ∈ G.lie) ∧
      (∀ j, ∀ᵐ x ∂domainMeasure U, x ∉ tsupport f → q j x = 0) ∧
      (∀ j, q j =ᵐ[domainMeasure U] OpenWeakGaugeConjugation.rawValue S (fun x => f x j)) ∧
      (∀ j, E j =ᵐ[domainMeasure U] OpenWeakGaugeConjugation.rawGradient S D (fun x => f x j)) ∧
      (χ =ᵐ[domainMeasure U] HilbertArrayLp.assemble (domainMeasure U) 2 q) ∧
      (∀ᵐ x ∂domainMeasure U, ‖χ x‖ ≤ 2*C) ∧
      (χ =ᵐ[domainMeasure U] fun x => GaugeForcing.action (S x) (S x) (f x)) := by
  have hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1 :=
    hG.mono fun x hx => G.orthogonal (S x) hx
  have hcj (j : Fin 4) : HasCompactSupport (fun x => f x j) := hc.comp_left (g := fun A : CoefficientFiber rank => A j) rfl
  choose B hB using fun j => (hcj j).exists_bound_of_continuous (hf j).continuous
  let C : ℝ := ∑ j : Fin 4, max 0 (B j)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hb (j : Fin 4) (x : Domain) : ‖f x j‖ ≤ C :=
    (hB j x).trans ((le_max_right _ _).trans (Finset.single_le_sum
      (fun k _ => show 0 ≤ max 0 (B k) from le_max_left _ _) (Finset.mem_univ j)))
  let q := fun j => OpenGaugeTestData.value S hS (fun x => f x j) (hf j) (hcj j) 2
  let E := fun j => OpenGaugeTestData.gradient S D hS (fun x => f x j) (hf j) (hcj j)
  let v := fun j => OpenGaugeTestData.value S hS (fun x => f x j) (hf j) (hcj j) ∞
  let χ := HilbertArrayLp.assemble (domainMeasure U) ∞ v
  have hq (j : Fin 4) : q j =ᵐ[domainMeasure U] OpenWeakGaugeConjugation.rawValue S (fun x => f x j) :=
    OpenGaugeTestData.value_ae S hS (fun x => f x j) (hf j) (hcj j) 2
  have hv (j : Fin 4) : v j =ᵐ[domainMeasure U] OpenWeakGaugeConjugation.rawValue S (fun x => f x j) :=
    OpenGaugeTestData.value_ae S hS (fun x => f x j) (hf j) (hcj j) ∞
  refine ⟨C,q,E,χ,hC,fun j => OpenGaugeTestData.weakGradient S D hS (fun x => f x j) (hf j) (hcj j) hU hw,
    fun j => OpenGaugeTestData.bound S hS (fun x => f x j) (hf j) (hcj j) 2 (hb j),?_,?_,hq,
    fun j => OpenGaugeTestData.gradient_ae S D hS (fun x => f x j) (hf j) (hcj j),?_,?_,?_⟩
  · intro j
    filter_upwards [hq j,hG] with x he hg
    rw [he,OpenWeakGaugeConjugation.rawValue]
    simpa only [ClosedMatrixGroup.conjugate,MatrixFiber.transpose_transpose] using
      G.conjugate_mem (G.transpose_mem hg) (hl x j)
  · intro j
    filter_upwards [hq j] with x he
    intro hx
    rw [he,OpenWeakGaugeConjugation.rawValue,image_eq_zero_of_notMem_tsupport hx]
    simp only [PiLp.zero_apply,mul_zero,zero_mul]
  · filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure U) ∞ v,
      HilbertArrayLp.assemble_ae (domainMeasure U) 2 q,
      ae_all_iff.mpr (fun j => (hq j).trans (hv j).symm)] with x hTop h₂ he
    rw [hTop,h₂]
    exact PiLp.ext fun j => (he j).symm
  · filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure U) ∞ v,
      ae_all_iff.mpr (fun j => OpenGaugeTestData.bound S hS (fun x => f x j) (hf j) (hcj j) ∞ (hb j))] with x he hx
    rw [he]
    exact BoundedCompactOneFormApproximation.norm_array_le hC _ hx
  · filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure U) ∞ v,ae_all_iff.mpr hv] with x he hx
    rw [he]
    exact PiLp.ext fun j => hx j

end
end YangMillsUniqueness.Gauge.OpenGaugeOneFormTests
