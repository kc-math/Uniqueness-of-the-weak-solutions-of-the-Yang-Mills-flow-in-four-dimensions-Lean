import YangMillsUniqueness.Spatial.LocalWeakGradientUniqueness

/-! Whole-space weak gradients are determined by the actual compact
smooth tests. Only local integrability follows from L2; finite total
Euclidean volume is neither assumed nor used. -/

namespace YangMillsUniqueness.Spatial.GlobalWeakGradientUniqueness
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem weakGradient_unique (q : Domain → MatrixFiber rank)
    (D D' : Lp (CoefficientFiber rank) 2 (volume : Measure Domain))
    (hD : WeakGradient univ q D) (hD' : WeakGradient univ q D') : D=D' := by
  have hi (i : Fin 4) : ∀ᵐ x ∂volume,D x i=D' x i := by
    have hDi : MemLp (fun x => D x i) 2 (volume : Measure Domain) :=
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).comp_memLp' (Lp.memLp D)
    have hDi' : MemLp (fun x => D' x i) 2 (volume : Measure Domain) :=
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).comp_memLp' (Lp.memLp D')
    have hz : ∀ᵐ x ∂volume,x∈(univ : Set Domain) → D x i-D' x i=0 := by
      apply isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (((hDi.sub hDi').locallyIntegrable (by norm_num)).locallyIntegrableOn univ)
      intro φ hφ hs hu
      have h₁ := hD φ hφ hs hu i
      have h₂ := hD' φ hφ hs hu i
      simp only [domainMeasure,Measure.restrict_univ] at h₁ h₂
      have he : (∫ x,φ x • D x i) = ∫ x,φ x • D' x i :=
        neg_injective (h₁.2.2.symm.trans h₂.2.2)
      change (∫ x,φ x • (D x i-D' x i))=0
      simp_rw [smul_sub]
      rw [integral_sub h₁.2.1 h₂.2.1,he,sub_self]
    exact hz.mono (fun x hx => sub_eq_zero.mp (hx (mem_univ x)))
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact PiLp.ext hx

end
end YangMillsUniqueness.Spatial.GlobalWeakGradientUniqueness
