import YangMillsUniqueness.Spatial.WeakCurl

/-!
# Uniqueness of the actual L2 distributional curvature

Subtracting two literal curvature equations cancels both their derivative
tests and their nonlinear commutator. The fundamental lemma for compact
C∞ tests then identifies every matrix coefficient almost everywhere.
-/

namespace YangMillsUniqueness.Spatial.WeakExterior

noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball_unique (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {c : Domain} {r : ℝ}

/-- An L2 curvature satisfying the actual distributional equation is
unique. No independently supplied gradient of the connection is used. -/
theorem weakCurvature_unique (a : Domain → CoefficientFiber rank)
    (F E : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r)))
    (hF : WeakCurvature (ball c r) a F) (hE : WeakCurvature (ball c r) a E) : F = E := by
  have hij (i j : Fin 4) : ∀ᵐ x ∂domainMeasure (ball c r), F x i j = E x i j := by
    let P := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j).comp
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i)
    have hFi : Integrable (fun x => F x i j) (domainMeasure (ball c r)) :=
      (P.comp_memLp' (Lp.memLp F)).integrable (by norm_num)
    have hEi : Integrable (fun x => E x i j) (domainMeasure (ball c r)) :=
      (P.comp_memLp' (Lp.memLp E)).integrable (by norm_num)
    have hz : ∀ᵐ x ∂domainMeasure (ball c r), x ∈ ball c r → F x i j - E x i j = 0 := by
      apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((hFi.sub hEi).locallyIntegrable.locallyIntegrableOn (ball c r))
      intro φ hφ hs hu
      obtain ⟨_h₁, _h₂, h₃, he⟩ := hF φ hφ hs hu i j
      obtain ⟨_k₁, _k₂, k₃, ke⟩ := hE φ hφ hs hu i j
      have hid : (∫ x, φ x • (F x - HilbertCurvature.bracketFiber (a x) (a x)) i j
          ∂domainMeasure (ball c r)) =
          ∫ x, φ x • (E x - HilbertCurvature.bracketFiber (a x) (a x)) i j
            ∂domainMeasure (ball c r) := neg_injective (he.symm.trans ke)
      have hpoint (x : Domain) : φ x • (F x i j - E x i j) =
          φ x • (F x - HilbertCurvature.bracketFiber (a x) (a x)) i j -
            φ x • (E x - HilbertCurvature.bracketFiber (a x) (a x)) i j := by
        simp only [PiLp.sub_apply, smul_sub]
        abel
      change (∫ x, φ x • (F x i j - E x i j) ∂domainMeasure (ball c r)) = 0
      simp_rw [hpoint]
      rw [integral_sub h₃ k₃, hid, sub_self]
    filter_upwards [hz, self_mem_ae_restrict isOpen_ball.measurableSet] with x hx hu
    exact sub_eq_zero.mp (hx hu)
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hij i))] with x hx
  exact PiLp.ext (fun i => PiLp.ext (hx i))

end
end YangMillsUniqueness.Spatial.WeakExterior
