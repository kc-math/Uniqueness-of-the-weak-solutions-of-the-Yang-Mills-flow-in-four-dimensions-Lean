import YangMillsUniqueness.Spatial.BoundedCompactLieApproximation
import YangMillsUniqueness.Spatial.HilbertArrayContinuity
import YangMillsUniqueness.Geometry.HilbertCurvature

/-! Actual bounded compact smooth Lie-valued approximation of a complete
one-form weak-Sobolev array. Both assembled L2 fields converge, the literal
derivative tensor is retained, and a common pointwise bound holds for
every smooth approximant in the chosen open domain. -/

namespace YangMillsUniqueness.Spatial.BoundedCompactOneFormApproximation
noncomputable section
open MeasureTheory Geometry Set Function Filter WeakCoulombAlignment HilbertCurvature
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem norm_array_le {C : ℝ} (hC : 0≤C) (A : CoefficientFiber rank)
    (hA : ∀ i, ‖A i‖≤C) : ‖A‖≤2*C := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _i : Fin 4, C^2 := Finset.sum_le_sum (fun i _ =>
      (sq_le_sq₀ (norm_nonneg _) hC).mpr (hA i))
    _ = (2*C)^2 := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem exists_approximation (G : ClosedMatrixGroup rank)
    (q : Fin 4 → Lp (MatrixFiber rank) 2 (volume : Measure Domain))
    (D : Fin 4 → Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (hweak : ∀ i, WeakGradient univ (q i) (D i)) {C : ℝ} (hC : 0≤C)
    (hbound : ∀ i, ∀ᵐ x ∂volume, ‖q i x‖≤C) (hLie : ∀ i, ∀ᵐ x ∂volume, q i x∈G.lie)
    {K U : Set Domain} (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U)
    (hsupport : ∀ i, ∀ᵐ x ∂volume, x∉K → q i x=0) :
    ∃ (f : ℕ → Domain → CoefficientFiber rank)
      (qₙ : ℕ → Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
      (Dₙ : ℕ → Lp (TensorFiber rank) 2 (volume : Measure Domain)),
      (∀ n i, ContDiff ℝ (⊤ : ℕ∞) (fun x => f n x i)) ∧
      (∀ n x, ‖f n x‖≤2*C) ∧ (∀ n x i, f n x i∈G.lie) ∧
      (∀ n, HasCompactSupport (f n)) ∧ (∀ n, tsupport (f n)⊆U) ∧
      (∀ n, qₙ n =ᵐ[volume] f n) ∧
      (∀ n, Dₙ n =ᵐ[volume] fun x => WithLp.toLp 2 (fun i : Fin 4 =>
        WithLp.toLp 2 (fun j : Fin 4 => fderiv ℝ (fun y => f n y i) x (EuclideanSpace.single j 1)))) ∧
      Tendsto qₙ atTop (𝓝 (HilbertArrayLp.assemble volume 2 q)) ∧
      Tendsto Dₙ atTop (𝓝 (HilbertArrayLp.assemble volume 2 D)) := by
  choose f qn Dn hs hb hl hc hu hv hd hvl hdl using fun i =>
    BoundedCompactLieApproximation.exists_approximation G (q i) (D i) (hweak i)
      (hbound i) (hLie i) hK hU hKU (hsupport i)
  let F : ℕ → Domain → CoefficientFiber rank := fun n x => WithLp.toLp 2 (fun i => f i n x)
  have hsupportF (n : ℕ) : tsupport (F n)⊆⋃ i : Fin 4, tsupport (f i n) := by
    apply closure_minimal _ (isCompact_iUnion (fun i => hc i n)).isClosed
    intro x hx
    by_contra hnot
    apply hx
    apply PiLp.ext
    intro i
    change f i n x=0
    exact image_eq_zero_of_notMem_tsupport (fun hi => hnot (mem_iUnion.mpr ⟨i,hi⟩))
  refine ⟨F,fun n => HilbertArrayLp.assemble volume 2 (fun i => qn i n),
    fun n => HilbertArrayLp.assemble volume 2 (fun i => Dn i n),
    fun n i => hs i n,?_,fun n x i => hl i n x,?_,?_,?_,?_,
    HilbertArrayLp.tendsto_assemble volume 2 hvl,HilbertArrayLp.tendsto_assemble volume 2 hdl⟩
  · intro n x
    exact norm_array_le hC (F n x) (fun i => hb i n x)
  · intro n
    exact (isCompact_iUnion (fun i => hc i n)).of_isClosed_subset (isClosed_tsupport _) (hsupportF n)
  · intro n
    exact (hsupportF n).trans (iUnion_subset (fun i => hu i n))
  · intro n
    filter_upwards [HilbertArrayLp.assemble_ae volume 2 (fun i => qn i n),
      ae_all_iff.mpr (fun i => hv i n)] with x ha hi
    rw [ha]
    apply PiLp.ext
    intro i
    exact hi i
  · intro n
    filter_upwards [HilbertArrayLp.assemble_ae volume 2 (fun i => Dn i n),
      ae_all_iff.mpr (fun i => hd i n)] with x ha hi
    rw [ha]
    apply PiLp.ext
    intro i
    exact hi i

end
end YangMillsUniqueness.Spatial.BoundedCompactOneFormApproximation
