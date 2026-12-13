import YangMillsUniqueness.Spatial.WeakPoissonCalculus

/-!
# Boundary-free localization of the actual divergence equation

Multiplying by a compact interior cutoff constructs a global L2 field
and the exact divergence chi*f + dchi dot a. The differentiated-cutoff
term is retained. Only the cutoff product is extended as a weak field.
-/

namespace YangMillsUniqueness.Spatial.WeakDivergenceCutoff

noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment WeakDivergence WeakPoissonCalculus WeakCutoff
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem compact_smul_memLp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set Domain} (hU : MeasurableSet U) {χ : Domain → ℝ}
    (hχ : Continuous χ) (hs : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    {q : Domain → V} (hq : MemLp q 2 (domainMeasure U)) :
    MemLp (fun x => χ x • q x) 2 volume := by
  have hm : MemLp (fun x => χ x • q x) 2 (domainMeasure U) :=
    (hχ.memLp_top_of_hasCompactSupport hs (domainMeasure U)).smul hq
  have he := (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr hm
  rw [Set.indicator_eq_self.mpr (show Function.support (fun x => χ x • q x) ⊆ U from by
    intro x hx
    by_contra hn
    exact hx (by
      change χ x • q x = 0
      rw [image_eq_zero_of_notMem_tsupport (fun hc => hn (hχU hc)), zero_smul]))] at he
  exact he

def forcing (χ : Domain → ℝ) (a : Domain → CoefficientFiber rank) (f : Domain → MatrixFiber rank)
    (x : Domain) : MatrixFiber rank := χ x • f x + ∑ i : Fin 4, testDerivative χ x i • a x i

theorem forcing_zero {χ : Domain → ℝ} {a : Domain → CoefficientFiber rank}
    {f : Domain → MatrixFiber rank} {x : Domain} (hx : x ∉ tsupport χ) : forcing χ a f x = 0 := by
  simp only [forcing, image_eq_zero_of_notMem_tsupport hx, testDerivative,
    fderiv_of_notMem_tsupport ℝ hx, zero_apply,
    zero_smul, Finset.sum_const_zero, add_zero]

theorem forcing_memLp {U : Set Domain} (hU : MeasurableSet U)
    {χ : Domain → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hs : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) {a : Domain → CoefficientFiber rank} {f : Domain → MatrixFiber rank}
    (ha : MemLp a 2 (domainMeasure U)) (hf : MemLp f 2 (domainMeasure U)) :
    MemLp (forcing χ a f) 2 volume := by
  have hi (i : Fin 4) : MemLp (fun x => testDerivative χ x i • a x i) 2 volume :=
    compact_smul_memLp hU (testDerivative_smooth hχ i).continuous
      (hs.fderiv_apply ℝ (EuclideanSpace.single i 1)) ((testDerivative_support χ i).trans hχU)
      ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).comp_memLp' ha)
  exact (compact_smul_memLp hU hχ.continuous hs hχU hf).add (memLp_finsetSum _ (fun i _ => hi i))

theorem divergence_cutoff {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]
    {χ : Domain → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hsχ : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) {a : Domain → CoefficientFiber rank} {f : Domain → MatrixFiber rank}
    (ha : MemLp a 2 (domainMeasure U)) (hf : MemLp f 2 (domainMeasure U))
    (hdiv : HasDivergence U a f) :
    HasDivergence univ (fun x => χ x • a x) (forcing χ a f) := by
  intro φ hφ hsφ _hu
  have hAi (i : Fin 4) : Integrable (fun x => a x i) (domainMeasure U) :=
    ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).comp_memLp' ha).integrable (by norm_num)
  have hdφ (i : Fin 4) := (testDerivative_smooth hφ i).continuous
  have hdχ (i : Fin 4) := (testDerivative_smooth hχ i).continuous
  have hiA (i : Fin 4) : Integrable (fun x => (χ x*testDerivative φ x i) • a x i) (domainMeasure U) :=
    (hAi i).smul_of_top_right ((hχ.continuous.mul (hdφ i)).memLp_top_of_hasCompactSupport hsχ.mul_right _)
  have hiB (i : Fin 4) : Integrable (fun x => (φ x*testDerivative χ x i) • a x i) (domainMeasure U) :=
    (hAi i).smul_of_top_right ((hφ.continuous.mul (hdχ i)).memLp_top_of_hasCompactSupport hsφ.mul_right _)
  have hiF : Integrable (fun x => (χ x*φ x) • f x) (domainMeasure U) :=
    (hf.integrable (by norm_num)).smul_of_top_right
      ((hχ.continuous.mul hφ.continuous).memLp_top_of_hasCompactSupport hsχ.mul_right _)
  have he := (hdiv (fun x => χ x*φ x) (hχ.mul hφ) hsχ.mul_right
    (tsupport_mul_subset_left.trans hχU)).2.2
  simp only [testDerivative_mul hχ hφ, add_smul] at he
  simp_rw [integral_add (hiA _) (hiB _)] at he
  rw [Finset.sum_add_distrib] at he
  have hl (i : Fin 4) : (fun x => testDerivative φ x i • (χ x • a x) i) =
      fun x => (χ x*testDerivative φ x i) • a x i := by
    funext x
    simp only [PiLp.smul_apply, smul_smul, mul_comm]
  have hr : (fun x => φ x • forcing χ a f x) =
      fun x => (χ x*φ x) • f x + ∑ i : Fin 4, (φ x*testDerivative χ x i) • a x i := by
    funext x
    simp only [forcing, smul_add, Finset.smul_sum, smul_smul, mul_comm]
  have hir : Integrable (fun x => φ x • forcing χ a f x) (domainMeasure U) := by
    rw [hr]
    exact hiF.add (integrable_finsetSum _ (fun i _ => hiB i))
  have hzl (i : Fin 4) (x : Domain) (hx : x ∉ U) : testDerivative φ x i • (χ x • a x) i = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hχU h)), zero_smul, PiLp.zero_apply, smul_zero]
  have hzr (x : Domain) (hx : x ∉ U) : φ x • forcing χ a f x = 0 := by
    rw [forcing_zero (fun h => hx (hχU h)), smul_zero]
  have hil (i : Fin 4) : IntegrableOn (fun x => testDerivative φ x i • (χ x • a x) i) U := by
    change Integrable _ (domainMeasure U)
    rw [hl i]
    exact hiA i
  have hir' : IntegrableOn (fun x => φ x • forcing χ a f x) U := hir
  simp only [domainMeasure, Measure.restrict_univ]
  refine ⟨fun i => (hil i).integrable_of_forall_notMem_eq_zero (hzl i),
    hir'.integrable_of_forall_notMem_eq_zero hzr, ?_⟩
  have hleft : (∑ i : Fin 4, ∫ x, testDerivative φ x i • (χ x • a x) i) =
      ∑ i : Fin 4, ∫ x in U, testDerivative φ x i • (χ x • a x) i :=
    Finset.sum_congr rfl fun i _ => (setIntegral_eq_integral_of_forall_compl_eq_zero (hzl i)).symm
  rw [hleft]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzr]
  simp_rw [hl]
  rw [hr]
  change (∑ i : Fin 4, ∫ x, (χ x*testDerivative φ x i) • a x i ∂domainMeasure U) =
    -(∫ x, (χ x*φ x) • f x + ∑ i : Fin 4, (φ x*testDerivative χ x i) • a x i ∂domainMeasure U)
  rw [integral_add hiF (integrable_finsetSum Finset.univ (fun i _ => hiB i)),
    integral_finsetSum Finset.univ (fun i _ => hiB i)]
  let X := ∑ i : Fin 4, ∫ x, (χ x*testDerivative φ x i) • a x i ∂domainMeasure U
  let Y := ∑ i : Fin 4, ∫ x, (φ x*testDerivative χ x i) • a x i ∂domainMeasure U
  let Z := ∫ x, (χ x*φ x) • f x ∂domainMeasure U
  change X+Y = -Z at he
  change X = -(Z+Y)
  calc
    X = (X+Y)-Y := by abel
    _ = -Z-Y := by rw [he]
    _ = -(Z+Y) := by abel

end
end YangMillsUniqueness.Spatial.WeakDivergenceCutoff
