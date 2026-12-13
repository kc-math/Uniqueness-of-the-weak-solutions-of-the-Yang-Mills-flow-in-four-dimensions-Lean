import YangMillsUniqueness.Spatial.WeakLinearCoulombAlignment

/-!
# Weak limits of the normal Coulomb identity

The actual normal Coulomb condition is an intersection of continuous
linear test kernels in L2. Its arbitrary Sobolev tests include potentials
that do not vanish at the boundary. All pairings are integrable by L2
Holder, and the condition passes to weak L2 limits along any nontrivial
filter. No smooth density, boundary trace theorem, or finite-volume
assumption is used.
-/

namespace YangMillsUniqueness.Spatial.WeakNormalCoulombLimit

noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2

variable {rank : ℕ} (U : Set Domain)

/-- An actual matrix potential together with its distributional L2 gradient. -/
structure Test where
  potential : Domain → MatrixFiber rank
  gradient : Domain → CoefficientFiber rank
  admissible : SobolevTest U potential gradient

/-- The genuine L2 class of the test gradient. -/
def testGradient (τ : Test (rank := rank) U) :
    Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  τ.admissible.gradient_memLp.toLp τ.gradient

theorem testGradient_ae (τ : Test (rank := rank) U) :
    testGradient U τ =ᵐ[domainMeasure U] τ.gradient :=
  τ.admissible.gradient_memLp.coeFn_toLp

/-- Pairing with each Sobolev gradient is a continuous real linear functional. -/
def testPairing (τ : Test (rank := rank) U) :
    Lp (CoefficientFiber rank) 2 (domainMeasure U) →L[ℝ] ℝ :=
  innerSL ℝ (testGradient U τ)

theorem testPairing_eq_inner (τ : Test (rank := rank) U)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    testPairing U τ A = inner ℝ A (testGradient U τ) := by
  change inner ℝ (testGradient U τ) A = inner ℝ A (testGradient U τ)
  exact real_inner_comm _ _

theorem test_integrable (τ : Test (rank := rank) U)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    Integrable (fun x => inner ℝ (A x) (τ.gradient x)) (domainMeasure U) := by
  apply (L2.integrable_inner (𝕜 := ℝ) A (testGradient U τ)).congr
  filter_upwards [testGradient_ae U τ] with x hx
  rw [hx]

theorem testPairing_apply (τ : Test (rank := rank) U)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    testPairing U τ A = ∫ x, inner ℝ (A x) (τ.gradient x) ∂domainMeasure U := by
  rw [testPairing_eq_inner, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testGradient_ae U τ] with x hx
  rw [hx]

/-- Normal Coulomb fields form the intersection of the actual test kernels. -/
def normalCoulombSpace : Submodule ℝ (Lp (CoefficientFiber rank) 2 (domainMeasure U)) :=
  ⨅ τ : Test (rank := rank) U, LinearMap.ker (testPairing U τ).toLinearMap

theorem mem_normalCoulombSpace_iff
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :
    A ∈ normalCoulombSpace U ↔ WeakNormalCoulomb U A := by
  simp only [normalCoulombSpace, Submodule.mem_iInf, LinearMap.mem_ker,ContinuousLinearMap.coe_coe]
  constructor
  · intro h ψ D htest _
    exact (testPairing_apply U ⟨ψ, D, htest⟩ A).symm.trans (h ⟨ψ, D, htest⟩)
  · intro h τ
    rw [testPairing_apply]
    exact h τ.potential τ.gradient τ.admissible (test_integrable U τ A)

theorem normalCoulombSpace_isClosed :
    IsClosed (normalCoulombSpace (rank := rank) U :
      Set (Lp (CoefficientFiber rank) 2 (domainMeasure U))) := by
  simp only [normalCoulombSpace, Submodule.coe_iInf]
  exact isClosed_iInter fun τ => ContinuousLinearMap.isClosed_ker (testPairing U τ)

theorem isClosed_weakNormalCoulomb :
    IsClosed {A : Lp (CoefficientFiber rank) 2 (domainMeasure U) |
      WeakNormalCoulomb U A} := by
  have hset : {A : Lp (CoefficientFiber rank) 2 (domainMeasure U) | WeakNormalCoulomb U A} =
      (normalCoulombSpace (rank := rank) U : Set (Lp (CoefficientFiber rank) 2 (domainMeasure U))) := by
    ext A
    exact (mem_normalCoulombSpace_iff U A).symm
  rw [hset]
  exact normalCoulombSpace_isClosed (rank := rank) U

/-- Weak convergence against every actual L2 coefficient field preserves
the full normal Coulomb identity, including its boundary-sensitive tests. -/
theorem weakNormalCoulomb_of_weak_tendsto {ι : Type*} {f : Filter ι} [NeBot f]
    {A : ι → Lp (CoefficientFiber rank) 2 (domainMeasure U)}
    {A₀ : Lp (CoefficientFiber rank) 2 (domainMeasure U)}
    (hC : ∀ᶠ n in f, WeakNormalCoulomb U (A n))
    (hweak : ∀ z : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      Tendsto (fun n => inner ℝ (A n) z) f (𝓝 (inner ℝ A₀ z))) :
    WeakNormalCoulomb U A₀ := by
  apply (mem_normalCoulombSpace_iff U A₀).mp
  simp only [normalCoulombSpace, Submodule.mem_iInf, LinearMap.mem_ker,ContinuousLinearMap.coe_coe]
  intro τ
  rw [testPairing_eq_inner]
  have he : (fun n => inner ℝ (A n) (testGradient U τ)) =ᶠ[f] fun _ => 0 := by
    filter_upwards [hC] with n hn
    rw [← testPairing_eq_inner, testPairing_apply]
    exact hn τ.potential τ.gradient τ.admissible (test_integrable U τ (A n))
  exact tendsto_nhds_unique (hweak (testGradient U τ))
    (tendsto_const_nhds.congr' he.symm)

end
end YangMillsUniqueness.Spatial.WeakNormalCoulombLimit
