import YangMillsUniqueness.Spatial.WeakSobolevClosed
import YangMillsUniqueness.Spatial.WeakNeumannSolver

/-!
# Neumann existence on the actual closed weak Sobolev graph

The Hilbert space, its completeness, its actual distributional gradients,
and coverage of every mean-zero weak Sobolev pair are constructed in
`WeakSobolevClosed`. This file supplies the L4 value map from a precisely
stated strong critical domain inequality and applies Lax--Milgram on that
concrete graph. The only remaining domain estimates are the ordinary L2
Poincare bound and the critical L4 membership/bound; neither a solution,
an inverse operator, nor a Sobolev-space closure assumption is supplied.

The resulting equation is tested against every actual mean-zero L2 field
with an L2 distributional gradient. Proving the two domain inequalities
on balls and imposing the intended Lie algebra remain separate tasks.
-/

namespace YangMillsUniqueness.Spatial.WeakSobolevNeumann

noncomputable section
open MeasureTheory Geometry Set
open WeakCoulombAlignment WeakSobolevClosed
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {rank : ℕ} (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]

/-- The ordinary mean-zero Poincare inequality, for actual weak gradients. -/
def MeanZeroPoincare (P : ℝ) : Prop :=
  ∀ (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U)),
    WeakGradient U q D → (∫ x, q x ∂domainMeasure U) = 0 → ‖q‖ ≤ P * ‖D‖

/-- The strong critical domain inequality includes L4 membership, unlike
an inequality conditional on an already supplied L4 representative. -/
def StrongCriticalBound (C : ℝ) : Prop :=
  ∀ (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U)),
    WeakGradient U q D → (∫ x, q x ∂domainMeasure U) = 0 →
      MemLp q 4 (domainMeasure U) ∧
        (eLpNorm q 4 (domainMeasure U)).toReal ≤ C * ‖D‖

variable {C P : ℝ}

theorem value_memLp_four (hPS : StrongCriticalBound (rank := rank) U C)
    (z : MeanZeroSpace (rank := rank) U) : MemLp (value U z) 4 (domainMeasure U) := by
  obtain ⟨hd, hm⟩ := (mem_meanZeroGraph_iff U z.val).mp z.property
  exact (hPS (value U z) (gradient U z) hd hm).1

def valueL4 (hPS : StrongCriticalBound (rank := rank) U C)
    (z : MeanZeroSpace (rank := rank) U) : Lp (MatrixFiber rank) 4 (domainMeasure U) :=
  (value_memLp_four U hPS z).toLp (value U z)

theorem valueL4_ae (hPS : StrongCriticalBound (rank := rank) U C)
    (z : MeanZeroSpace (rank := rank) U) :
    valueL4 U hPS z =ᵐ[domainMeasure U] value U z :=
  (value_memLp_four U hPS z).coeFn_toLp

theorem norm_valueL4_le (hPS : StrongCriticalBound (rank := rank) U C)
    (z : MeanZeroSpace (rank := rank) U) :
    ‖valueL4 U hPS z‖ ≤ C * ‖gradient U z‖ := by
  obtain ⟨hd, hm⟩ := (mem_meanZeroGraph_iff U z.val).mp z.property
  rw [valueL4, Lp.norm_toLp]
  exact (hPS (value U z) (gradient U z) hd hm).2

private def valueL4Linear (hPS : StrongCriticalBound (rank := rank) U C) :
    MeanZeroSpace (rank := rank) U →ₗ[ℝ] Lp (MatrixFiber rank) 4 (domainMeasure U) where
  toFun := valueL4 U hPS
  map_add' z w := by
    apply Lp.ext
    filter_upwards [valueL4_ae U hPS (z + w), valueL4_ae U hPS z, valueL4_ae U hPS w,
      Lp.coeFn_add (value U z) (value U w), Lp.coeFn_add (valueL4 U hPS z) (valueL4 U hPS w)]
      with x hzw hz hw hv hsum
    rw [map_add] at hzw
    rw [hzw, hv, hsum]
    simp only [Pi.add_apply, hz, hw]
  map_smul' r z := by
    apply Lp.ext
    filter_upwards [valueL4_ae U hPS (r • z), valueL4_ae U hPS z,
      Lp.coeFn_smul r (value U z), Lp.coeFn_smul r (valueL4 U hPS z)] with x hrz hz hv hsmul
    rw [map_smul] at hrz
    change valueL4 U hPS (r • z) x = (r • valueL4 U hPS z) x
    rw [hrz, hv, hsmul]
    simp only [Pi.smul_apply, hz]

/-- The actual L4 embedding of the constructed graph space. -/
def valueL4L (hPS : StrongCriticalBound (rank := rank) U C) (hC : 0 ≤ C) :
    MeanZeroSpace (rank := rank) U →L[ℝ] Lp (MatrixFiber rank) 4 (domainMeasure U) :=
  (valueL4Linear U hPS).mkContinuous C (fun z =>
    (norm_valueL4_le U hPS z).trans
      (mul_le_mul_of_nonneg_left
        (WithLp.norm_snd_le (p := 2) (α := Lp (MatrixFiber rank) 2 (domainMeasure U))
          (β := Lp (CoefficientFiber rank) 2 (domainMeasure U)) z.val) hC))

@[simp] theorem valueL4L_apply (hPS : StrongCriticalBound (rank := rank) U C) (hC : 0 ≤ C)
    (z : MeanZeroSpace (rank := rank) U) : valueL4L U hPS hC z = valueL4 U hPS z := rfl

/-- The displayed weak differential form on the concrete graph space. -/
def form (hPS : StrongCriticalBound (rank := rank) U C) (hC : 0 ≤ C)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure U)) :
    MeanZeroSpace (rank := rank) U →L[ℝ] MeanZeroSpace (rank := rank) U →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp
    (gradient U + (WeakNeumannSolver.bracketL (domainMeasure U) a).comp (valueL4L U hPS hC))
    (gradient U)

@[simp] theorem form_apply (hPS : StrongCriticalBound (rank := rank) U C) (hC : 0 ≤ C)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure U)) (z w : MeanZeroSpace (rank := rank) U) :
    form U hPS hC a z w = inner ℝ (gradient U z) (gradient U w) +
      inner ℝ (WeakNeumannSolver.bracketL (domainMeasure U) a (valueL4 U hPS z)) (gradient U w) := by
  simp [form]

theorem form_gradient_coercivity (hPS : StrongCriticalBound (rank := rank) U C) (hC : 0 ≤ C)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure U)) (z : MeanZeroSpace (rank := rank) U) :
    (1 - 2 * C * ‖a‖) * ‖gradient U z‖ ^ 2 ≤ form U hPS hC a z z := by
  have hb : ‖WeakNeumannSolver.bracketL (domainMeasure U) a (valueL4 U hPS z)‖ ≤
      2 * C * ‖a‖ * ‖gradient U z‖ := by
    calc
      _ ≤ 2 * ‖a‖ * ‖valueL4 U hPS z‖ := WeakNeumannSolver.norm_bracketL_le _ _ _
      _ ≤ 2 * ‖a‖ * (C * ‖gradient U z‖) :=
        mul_le_mul_of_nonneg_left (norm_valueL4_le U hPS z) (by positivity)
      _ = _ := by ring
  have hi := (abs_le.mp (abs_real_inner_le_norm
    (WeakNeumannSolver.bracketL (domainMeasure U) a (valueL4 U hPS z)) (gradient U z))).1
  have hm := mul_le_mul_of_nonneg_right hb (norm_nonneg (gradient U z))
  rw [form_apply, real_inner_self_eq_norm_sq]
  nlinarith

theorem graph_norm_le_gradient (hP : MeanZeroPoincare (rank := rank) U P) (hP0 : 0 ≤ P)
    (z : MeanZeroSpace (rank := rank) U) :
    ‖z‖ ^ 2 ≤ (1 + P ^ 2) * ‖gradient U z‖ ^ 2 := by
  obtain ⟨hd, hm⟩ := (mem_meanZeroGraph_iff U z.val).mp z.property
  have hp := (sq_le_sq₀ (norm_nonneg (value U z))
    (mul_nonneg hP0 (norm_nonneg (gradient U z)))).mpr (hP (value U z) (gradient U z) hd hm)
  rw [graph_norm_sq]
  nlinarith

theorem form_isCoercive (hP : MeanZeroPoincare (rank := rank) U P) (hP0 : 0 ≤ P)
    (hPS : StrongCriticalBound (rank := rank) U C) (hC : 0 ≤ C)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure U)) (hsmall : 2 * C * ‖a‖ < 1) :
    IsCoercive (E := MeanZeroSpace (rank := rank) U) (form U hPS hC a) := by
  have hk : 0 < 1 - 2 * C * ‖a‖ := sub_pos.mpr hsmall
  have hp : 0 < 1 + P ^ 2 := by positivity
  refine ⟨(1 - 2 * C * ‖a‖) / (1 + P ^ 2), div_pos hk hp, ?_⟩
  intro z
  calc
    _ = ((1 - 2 * C * ‖a‖) / (1 + P ^ 2)) * ‖z‖ ^ 2 := by ring
    _ ≤ ((1 - 2 * C * ‖a‖) / (1 + P ^ 2)) * ((1 + P ^ 2) * ‖gradient U z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (graph_norm_le_gradient U hP hP0 z) (div_pos hk hp).le
    _ = (1 - 2 * C * ‖a‖) * ‖gradient U z‖ ^ 2 := by
      rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']
    _ ≤ _ := form_gradient_coercivity U hPS hC a z

theorem exists_graph_solution (hP : MeanZeroPoincare (rank := rank) U P) (hP0 : 0 ≤ P)
    (hPS : StrongCriticalBound (rank := rank) U C) (hC : 0 ≤ C)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure U)) (hsmall : 2 * C * ‖a‖ < 1)
    (B : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    ∃! z : MeanZeroSpace (rank := rank) U,
      ∀ w, form U hPS hC a z w = -inner ℝ B (gradient U w) := by
  let hc := form_isCoercive U hP hP0 hPS hC a hsmall
  let l : MeanZeroSpace (rank := rank) U →L[ℝ] ℝ := -((innerSL ℝ B).comp (gradient U))
  let f := (InnerProductSpace.toDual ℝ (MeanZeroSpace (rank := rank) U)).symm l
  let z := hc.continuousLinearEquivOfBilin.symm f
  have hz : hc.continuousLinearEquivOfBilin z = f := hc.continuousLinearEquivOfBilin.apply_symm_apply f
  have hf (w : MeanZeroSpace (rank := rank) U) : inner ℝ f w = -inner ℝ B (gradient U w) := by
    simp [f, l, InnerProductSpace.toDual_symm_apply]
  refine ⟨z, ?_, ?_⟩
  · intro w
    rw [← hc.continuousLinearEquivOfBilin_apply, hz, hf]
  · intro z' hz'
    apply hc.continuousLinearEquivOfBilin.injective
    rw [hz]
    apply ext_inner_right ℝ
    intro w
    rw [hc.continuousLinearEquivOfBilin_apply, hf]
    exact hz' w

theorem graph_solution_gradient_bound (hPS : StrongCriticalBound (rank := rank) U C) (hC : 0 ≤ C)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure U)) (hsmall : 2 * C * ‖a‖ < 1)
    (B : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    {z : MeanZeroSpace (rank := rank) U}
    (hz : ∀ w, form U hPS hC a z w = -inner ℝ B (gradient U w)) :
    ‖gradient U z‖ ≤ ‖B‖ / (1 - 2 * C * ‖a‖) := by
  have hk : 0 < 1 - 2 * C * ‖a‖ := sub_pos.mpr hsmall
  have hb := form_gradient_coercivity U hPS hC a z
  rw [hz z] at hb
  have hi := (abs_le.mp (abs_real_inner_le_norm B (gradient U z))).1
  have hquad : (1 - 2 * C * ‖a‖) * ‖gradient U z‖ * ‖gradient U z‖ ≤
      ‖B‖ * ‖gradient U z‖ := by nlinarith
  by_cases hzero : ‖gradient U z‖ = 0
  · rw [hzero]
    exact div_nonneg (norm_nonneg _) hk.le
  · have hpos := (norm_nonneg (gradient U z)).lt_of_ne' hzero
    have hlin := (mul_le_mul_iff_left₀ hpos).mp hquad
    exact (le_div_iff₀ hk).mpr (by rwa [mul_comm] at hlin)

/-- Integrability of the literal commutator pairing for every graph test. -/
theorem perturbation_integrable (hPS : StrongCriticalBound (rank := rank) U C)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (z w : MeanZeroSpace (rank := rank) U) :
    Integrable (fun x => inner ℝ
      (WeakNeumannSolver.coefficientBracket (a x) (value U z x)) (gradient U w x)) (domainMeasure U) := by
  apply (WeakNeumannSolver.bracket_pairing_integrable (domainMeasure U)
    a (valueL4 U hPS z) (gradient U w)).congr
  filter_upwards [valueL4_ae U hPS z] with x hx
  rw [hx]

theorem form_eq_integrals (hPS : StrongCriticalBound (rank := rank) U C) (hC : 0 ≤ C)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure U))
    (z w : MeanZeroSpace (rank := rank) U) :
    form U hPS hC a z w =
      (∫ x, inner ℝ (gradient U z x) (gradient U w x) ∂domainMeasure U) +
        ∫ x, inner ℝ (WeakNeumannSolver.coefficientBracket (a x) (value U z x))
          (gradient U w x) ∂domainMeasure U := by
  rw [form_apply, L2.inner_def, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [WeakNeumannSolver.bracketL_ae (domainMeasure U) a (valueL4 U hPS z),
    valueL4_ae U hPS z] with x hb hv
  rw [hb, hv]

/-- Existence on the actual mean-zero weak Sobolev space. Every weak test
with zero Bochner mean is included. The two displayed domain inequalities
are the only remaining analytic assumptions beyond smallness of `a`.
The critical bound constructs L4 membership of the solution itself. -/
theorem exists_weakNeumann_solution
    (hP : MeanZeroPoincare (rank := rank) U P) (hP0 : 0 ≤ P)
    (hPS : StrongCriticalBound (rank := rank) U C) (hC : 0 ≤ C)
    (a : Lp (CoefficientFiber rank) 4 (domainMeasure U)) (hsmall : 2 * C * ‖a‖ < 1)
    (B : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    ∃ (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
      (D : Lp (CoefficientFiber rank) 2 (domainMeasure U)),
      WeakGradient U q D ∧ (∫ x, q x ∂domainMeasure U) = 0 ∧
      MemLp q 4 (domainMeasure U) ∧ ‖D‖ ≤ ‖B‖ / (1 - 2 * C * ‖a‖) ∧
      ∀ (φ : Lp (MatrixFiber rank) 2 (domainMeasure U))
        (E : Lp (CoefficientFiber rank) 2 (domainMeasure U)),
        WeakGradient U φ E → (∫ x, φ x ∂domainMeasure U) = 0 →
          (∫ x, inner ℝ (D x) (E x) ∂domainMeasure U) +
              (∫ x, inner ℝ (WeakNeumannSolver.coefficientBracket (a x) (q x)) (E x)
                ∂domainMeasure U) = -(∫ x, inner ℝ (B x) (E x) ∂domainMeasure U) := by
  obtain ⟨z, hz, _⟩ := exists_graph_solution U hP hP0 hPS hC a hsmall B
  obtain ⟨hd, hm⟩ := (mem_meanZeroGraph_iff U z.val).mp z.property
  refine ⟨value U z, gradient U z, hd, hm, value_memLp_four U hPS z,
    graph_solution_gradient_bound U hPS hC a hsmall B hz, ?_⟩
  intro φ E hφ hmean
  have h := hz (ofWeakGradient U φ E hφ hmean)
  rw [form_eq_integrals, L2.inner_def] at h
  simpa only [value_ofWeakGradient, gradient_ofWeakGradient] using h

end
end YangMillsUniqueness.Spatial.WeakSobolevNeumann
