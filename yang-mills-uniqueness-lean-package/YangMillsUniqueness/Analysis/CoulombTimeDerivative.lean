import YangMillsUniqueness.Analysis.BochnerPrimitiveDerivative
import YangMillsUniqueness.Spatial.WeakNormalCoulombLimit

/-!
# Normal Coulomb tests for an actual time velocity

Every Sobolev normal test is a bounded linear functional on coefficient
L2. Differentiating its locally zero value proves the full normal Coulomb
condition for a genuine strong time derivative. For a Bochner primitive,
the existing differentiation theorem proves this almost everywhere. No
boundary trace or separate normal boundary condition of the velocity is
assumed. Construction of the connection's primitive remains separate.
-/

namespace YangMillsUniqueness.CoulombTimeDerivative

noncomputable section
open MeasureTheory Geometry Spatial Set Filter
open WeakCoulombAlignment WeakNormalCoulombLimit
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (U : Set Domain)

theorem of_hasDerivAt {a : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure U)}
    {v : Lp (CoefficientFiber rank) 2 (domainMeasure U)} {t : ℝ}
    (hC : ∀ᶠ u in 𝓝 t, WeakNormalCoulomb U (a u)) (h : HasDerivAt a v t) : WeakNormalCoulomb U v := by
  apply (mem_normalCoulombSpace_iff U v).mp
  simp only [normalCoulombSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  intro τ
  have he : (testPairing U τ ∘ a) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [hC] with u hu
    rw [Function.comp_apply, testPairing_apply]
    exact hu τ.potential τ.gradient τ.admissible (test_integrable U τ (a u))
  have hd := (testPairing U τ).hasFDerivAt.comp_hasDerivAt t h
  exact hd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he)

theorem ae_of_primitive {T : ℝ}
    {a : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure U)}
    {a₀ : Lp (CoefficientFiber rank) 2 (domainMeasure U)}
    (v : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure U)) 2 (volume : Measure ℝ))
    (hprimitive : ∀ t ∈ Icc 0 T, a t-a₀ = ∫ u in 0..t, v u)
    (hC : ∀ t ∈ Icc 0 T, WeakNormalCoulomb U (a t)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), WeakNormalCoulomb U (v t) := by
  filter_upwards [BochnerPrimitiveDerivative.ae_hasDerivAt_of_primitive v hprimitive,
    ae_restrict_mem measurableSet_Ioo] with t ht htI
  apply of_hasDerivAt U _ ht
  filter_upwards [Ioo_mem_nhds htI.1 htI.2] with u hu
  exact hC u ⟨hu.1.le, hu.2.le⟩

theorem inner_gradient_eq_zero (v : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hC : WeakNormalCoulomb U v)
    (s : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure U)) (hw : WeakGradient U s D) :
    inner ℝ v D = 0 := by
  rw [L2.inner_def]
  exact hC s D ⟨Lp.memLp s, Lp.memLp D, hw⟩ (L2.integrable_inner v D)

end
end YangMillsUniqueness.CoulombTimeDerivative
