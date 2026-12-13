import YangMillsUniqueness.Spatial.BoundedTestCovariantLimit

/-! Strong L2 convergence of the same bounded test values gives the
componentwise convergence in measure used by the rough commutator limit.
The L-infinity norm bound is retained on finite-volume domains. -/

namespace YangMillsUniqueness.Spatial.BoundedTestValueLimit
noncomputable section
open MeasureTheory Geometry Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem coordinate_inMeasure
    (Q : ℕ → Lp (CoefficientFiber rank) 2 μ) (Q₀ : Lp (CoefficientFiber rank) 2 μ)
    (ψ : ℕ → Lp (CoefficientFiber rank) ∞ μ) (ψ₀ : Lp (CoefficientFiber rank) ∞ μ)
    (hQ : Tendsto Q atTop (𝓝 Q₀)) (he : ∀ n, Q n =ᵐ[μ] ψ n) (he₀ : Q₀ =ᵐ[μ] ψ₀) (j : Fin 4) :
    TendstoInMeasure μ (fun n x => ψ n x j) atTop (fun x => ψ₀ x j) := by
  let L := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j).compLpL 2 μ
  have hl : Tendsto (fun n => L (Q n)) atTop (𝓝 (L Q₀)) := (L.continuous.tendsto _).comp hQ
  apply (tendstoInMeasure_of_tendsto_Lp hl).congr
  · intro n
    filter_upwards [(PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j).coeFn_compLpL (Q n),he n]
      with x hp hx
    change L (Q n) x=ψ n x j
    rw [hp,hx]
    rfl
  · filter_upwards [(PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j).coeFn_compLpL Q₀,he₀]
      with x hp hx
    change L Q₀ x=ψ₀ x j
    rw [hp,hx]
    rfl

theorem norm_top_le [IsFiniteMeasure μ] (ψ : Lp (CoefficientFiber rank) ∞ μ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ C) : ‖ψ‖ ≤ C := by
  simpa only [ENNReal.toReal_top,inv_zero,Real.rpow_zero,one_mul] using Lp.norm_le_of_ae_bound hC hb

end
end YangMillsUniqueness.Spatial.BoundedTestValueLimit
