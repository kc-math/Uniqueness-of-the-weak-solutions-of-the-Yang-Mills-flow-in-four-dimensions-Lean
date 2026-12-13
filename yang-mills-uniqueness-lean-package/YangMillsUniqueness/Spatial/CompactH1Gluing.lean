import YangMillsUniqueness.Spatial.WeakGradientOpenLocalization
import YangMillsUniqueness.Spatial.WeakGradientLinearCalculus
import YangMillsUniqueness.Spatial.WeakCutoff

/-!
# Genuine H1 gluing across finite compactly supported open covers

The local values need agree only almost everywhere with the given field
on their own domains. Actual smooth partition weights produce globally
L2 cutoff pairs. Their sum supplies the weak derivative on the target.
Thus local H1 membership yields global H1 membership on a compact window;
an unproved global integrability assumption is not inserted.
-/

namespace YangMillsUniqueness.Spatial.CompactH1Gluing
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment WeakCutoff
open scoped ContDiff Topology ENNReal BigOperators Manifold
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {κ : Type*} [Fintype κ]
  (W : κ → Set Domain) (hW : ∀ k, IsOpen (W k)) [∀ k, IsFiniteMeasure (domainMeasure (W k))]
  {K U : Set Domain} (hU : IsOpen U) (hUK : U ⊆ K)
  (ρ : SmoothPartitionOfUnity κ 𝓘(ℝ, Domain) Domain K)
  (hρ : ρ.IsSubordinate W) (hcompact : ∀ k, HasCompactSupport (ρ k))
  (q : Domain → MatrixFiber rank)
  (a : ∀ k, Lp (MatrixFiber rank) 2 (domainMeasure (W k)))
  (d : ∀ k, Lp (CoefficientFiber rank) 2 (domainMeasure (W k)))
  (hd : ∀ k, WeakGradient (W k) (a k) (d k))
  (ha : ∀ k, a k =ᵐ[domainMeasure (W k)] q)

include hW hU hUK hρ hcompact hd ha in
theorem exists_pair : ∃ A : Lp (MatrixFiber rank) 2 (domainMeasure U),
    ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      A =ᵐ[domainMeasure U] q ∧ WeakGradient U A D := by
  classical
  have hχ (k : κ) : ContDiff ℝ (⊤ : ℕ∞) (ρ k) := (ρ k).contMDiff.contDiff
  have hb (k : κ) (x : Domain) (_hx : x ∈ W k) : ‖ρ k x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg k x)]
    exact ρ.le_one k x
  have hv (k : κ) : MemLp (cutoffValue (ρ k) (a k)) 2 volume :=
    cutoffValue_memLp (hW k).measurableSet (hχ k).continuous (hρ k) (Lp.memLp _) (hb k)
  have hg (k : κ) : MemLp (cutoffGradient (ρ k) (a k) (d k)) 2 volume := by
    obtain ⟨L, hL, hdL⟩ := exists_scalarGradient_bound ((hχ k).of_le (by simp)) (hcompact k)
    exact cutoffGradient_memLp (hW k).measurableSet ((hχ k).of_le (by simp)) (hρ k)
      (Lp.memLp _) (Lp.memLp _) (hb k) hL (fun x _ => hdL x)
  let Q : Domain → MatrixFiber rank := fun x => ∑ k : κ, cutoffValue (ρ k) (a k) x
  let G : Domain → CoefficientFiber rank := fun x => ∑ k : κ, cutoffGradient (ρ k) (a k) (d k) x
  have hQ : MemLp Q 2 volume := memLp_finsetSum _ (fun k _ => hv k)
  have hG : MemLp G 2 volume := memLp_finsetSum _ (fun k _ => hg k)
  have hweak : WeakGradient univ Q G := by
    have ht := WeakGradientLinearCalculus.sum Finset.univ
      (fun k => cutoffValue (ρ k) (a k)) (fun k => cutoffGradient (ρ k) (a k) (d k))
      (fun k _ => weakGradient_cutoff (hχ k) (hcompact k) (hρ k) (Lp.memLp _) (Lp.memLp _) (hd k))
    apply SmoothWeakGradient.weakGradient_congr ht Filter.EventuallyEq.rfl
    apply Filter.Eventually.of_forall
    intro x
    apply PiLp.ext
    intro i
    change (∑ k : κ, cutoffGradient (ρ k) (a k) (d k) x i) =
      (∑ k : κ, cutoffGradient (ρ k) (a k) (d k) x) i
    exact (map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i)
      (fun k => cutoffGradient (ρ k) (a k) (d k) x) Finset.univ).symm
  have hQa : Q =ᵐ[domainMeasure U] q := by
    have himp (k : κ) : ∀ᵐ x ∂(volume : Measure Domain), x ∈ W k → a k x = q x :=
      (ae_restrict_iff' (hW k).measurableSet).mp (ha k)
    filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr himp), ae_restrict_mem hU.measurableSet] with x hall hx
    have hsum : ∑ k : κ, ρ k x = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (hUK hx)
    calc
      Q x = ∑ k : κ, ρ k x • q x := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : ρ k x = 0
        · simp only [cutoffValue, hk, zero_smul]
        · exact congrArg (fun v : MatrixFiber rank => ρ k x • v)
            (hall k (hρ k (subset_tsupport (ρ k) hk)))
      _ = q x := by rw [← Finset.sum_smul, hsum, one_smul]
  have hQU := hQ.mono_measure (Measure.restrict_le_self : domainMeasure U ≤ volume)
  have hGU := hG.mono_measure (Measure.restrict_le_self : domainMeasure U ≤ volume)
  refine ⟨hQU.toLp Q, hGU.toLp G, hQU.coeFn_toLp.trans hQa, ?_⟩
  exact SmoothWeakGradient.weakGradient_congr
    (WeakGradientOpenLocalization.restrict hweak (subset_univ U)) hQU.coeFn_toLp.symm hGU.coeFn_toLp.symm

end
end YangMillsUniqueness.Spatial.CompactH1Gluing
