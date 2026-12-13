import YangMillsUniqueness.Spatial.WeakCurvatureUniqueness

/-! Canonical L2 weak curvature on every open finite-volume coordinate
patch. No full weak derivative of the connection is required. The literal
compact smooth test equations and the open-set fundamental lemma identify
the two actual curvature classes. -/

namespace YangMillsUniqueness.Spatial.WeakExterior
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem weakCurvature_unique_open (U : Set Domain) (hU : IsOpen U)
    [IsFiniteMeasure (domainMeasure U)]
    (a : Domain → CoefficientFiber rank)
    (F E : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure U))
    (hF : WeakCurvature U a F) (hE : WeakCurvature U a E) : F=E := by
  have hij (i j : Fin 4) : ∀ᵐ x ∂domainMeasure U, F x i j = E x i j := by
    let P := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j).comp
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i)
    have hFi : Integrable (fun x => F x i j) (domainMeasure U) :=
      (P.comp_memLp' (Lp.memLp F)).integrable (by norm_num)
    have hEi : Integrable (fun x => E x i j) (domainMeasure U) :=
      (P.comp_memLp' (Lp.memLp E)).integrable (by norm_num)
    have hz : ∀ᵐ x ∂domainMeasure U, x ∈ U → F x i j - E x i j = 0 := by
      apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((hFi.sub hEi).locallyIntegrable.locallyIntegrableOn U)
      intro φ hφ hs hu
      obtain ⟨_h₁, _h₂, h₃, he⟩ := hF φ hφ hs hu i j
      obtain ⟨_k₁, _k₂, k₃, ke⟩ := hE φ hφ hs hu i j
      have hid : (∫ x, φ x • (F x - HilbertCurvature.bracketFiber (a x) (a x)) i j
          ∂domainMeasure U) =
          ∫ x, φ x • (E x - HilbertCurvature.bracketFiber (a x) (a x)) i j
            ∂domainMeasure U := neg_injective (he.symm.trans ke)
      have hpoint (x : Domain) : φ x • (F x i j - E x i j) =
          φ x • (F x - HilbertCurvature.bracketFiber (a x) (a x)) i j -
            φ x • (E x - HilbertCurvature.bracketFiber (a x) (a x)) i j := by
        simp only [PiLp.sub_apply, smul_sub]
        abel
      change (∫ x, φ x • (F x i j - E x i j) ∂domainMeasure U) = 0
      simp_rw [hpoint]
      rw [integral_sub h₃ k₃, hid, sub_self]
    filter_upwards [hz, self_mem_ae_restrict hU.measurableSet] with x hx hu
    exact sub_eq_zero.mp (hx hu)
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hij i))] with x hx
  exact PiLp.ext (fun i => PiLp.ext (hx i))


end
end YangMillsUniqueness.Spatial.WeakExterior
