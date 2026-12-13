import YangMillsUniqueness.Spatial.WeakDivergenceCutoff

/-!
# Actual interior H2 construction for weak Poisson solutions

For a genuine H1 weak solution with L2 Laplacian, every compact interior
cutoff has constructed L2 second weak derivatives. The global forcing is
the exact chi*f + 2 dchi dot du + (Delta chi)*u. All cutoff terms are
proved L2 and every derivative is constructed by smoothing/weak limits.
No H2 regularity, inverse, or classical boundary trace is a premise.
-/

namespace YangMillsUniqueness.Spatial.WeakPoissonLocalization

noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment WeakDivergence WeakPoissonCalculus WeakCutoff WeakDivergenceCutoff
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem cutoffGradient_memLp_general {U : Set Domain} (hU : MeasurableSet U)
    {χ : Domain → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hsχ : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    (hq : MemLp q 2 (domainMeasure U)) (hD : MemLp D 2 (domainMeasure U)) :
    MemLp (cutoffGradient χ q D) 2 volume := by
  have hm (i : Fin 4) : MemLp (fun x => testDerivative χ x i • q x) 2 volume :=
    compact_smul_memLp hU (testDerivative_smooth hχ i).continuous
      (hsχ.fderiv_apply ℝ (EuclideanSpace.single i 1)) ((testDerivative_support χ i).trans hχU) hq
  have hfirst : MemLp (fun x => tensor (scalarGradient χ x) (q x)) 2 volume :=
    MemLp.of_eval_piLp (fun i => hm i)
  have hsecond := compact_smul_memLp hU hχ.continuous hsχ hχU hD
  simpa only [Pi.add_def, ← cutoffGradient_eq] using hfirst.add hsecond

def localizedForcing (χ : Domain → ℝ) (q : Domain → MatrixFiber rank)
    (D : Domain → CoefficientFiber rank) (f : Domain → MatrixFiber rank) (x : Domain) : MatrixFiber rank :=
  (∑ i : Fin 4, cutoffGradient (fun y => testDerivative χ y i) q D x i) + forcing χ D f x

theorem localizedForcing_apply (χ : Domain → ℝ) (q : Domain → MatrixFiber rank)
    (D : Domain → CoefficientFiber rank) (f : Domain → MatrixFiber rank) (x : Domain) :
    localizedForcing χ q D f x = χ x • f x +
      (∑ i : Fin 4, testDerivative χ x i • D x i) +
      ∑ i : Fin 4, (testDerivative (fun y => testDerivative χ y i) x i • q x + testDerivative χ x i • D x i) := by
  simp only [localizedForcing, cutoffGradient_apply, WeakDivergenceCutoff.forcing]
  abel

theorem localizedForcing_memLp {U : Set Domain} (hU : MeasurableSet U)
    {χ : Domain → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hsχ : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    {f : Domain → MatrixFiber rank} (hq : MemLp q 2 (domainMeasure U))
    (hD : MemLp D 2 (domainMeasure U)) (hf : MemLp f 2 (domainMeasure U)) :
    MemLp (localizedForcing χ q D f) 2 volume := by
  have hm (i : Fin 4) : MemLp (fun x => cutoffGradient (fun y => testDerivative χ y i) q D x i) 2 volume :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).comp_memLp'
      (cutoffGradient_memLp_general hU (testDerivative_smooth hχ i)
        (hsχ.fderiv_apply ℝ (EuclideanSpace.single i 1)) ((testDerivative_support χ i).trans hχU) hq hD)
  exact (memLp_finsetSum _ (fun i _ => hm i)).add (forcing_memLp hU hχ hsχ hχU hD hf)

theorem localized_divergence {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]
    {χ : Domain → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hsχ : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    {f : Domain → MatrixFiber rank} (hq : MemLp q 2 (domainMeasure U))
    (hD : MemLp D 2 (domainMeasure U)) (hf : MemLp f 2 (domainMeasure U))
    (hw : WeakGradient U q D) (hdiv : HasDivergence U D f) :
    HasDivergence univ (cutoffGradient χ q D) (localizedForcing χ q D f) := by
  have hb (i : Fin 4) : WeakGradient univ
      (fun x => tensor (scalarGradient χ x) (q x) i)
      (cutoffGradient (fun y => testDerivative χ y i) q D) :=
    weakGradient_cutoff (testDerivative_smooth hχ i)
      (hsχ.fderiv_apply ℝ (EuclideanSpace.single i 1)) ((testDerivative_support χ i).trans hχU) hq hD hw
  have he := divergence_add (divergence_of_component_gradients _ _ hb)
    (divergence_cutoff hχ hsχ hχU hD hf hdiv)
  change HasDivergence univ (fun x => cutoffGradient χ q D x)
    (fun x => (∑ i : Fin 4, cutoffGradient (fun y => testDerivative χ y i) q D x i) + forcing χ D f x)
      at he
  exact he

theorem exists_cutoff_second_derivatives {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]
    (hU : MeasurableSet U) {χ : Domain → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hsχ : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank} {f : Domain → MatrixFiber rank}
    (hq : MemLp q 2 (domainMeasure U)) (hD : MemLp D 2 (domainMeasure U))
    (hf : MemLp f 2 (domainMeasure U)) (hw : WeakGradient U q D) (hdiv : HasDivergence U D f) :
    let g := (localizedForcing_memLp hU hχ hsχ hχU hq hD hf).toLp (localizedForcing χ q D f)
    ∃ H : Fin 4 → Lp (CoefficientFiber rank) 2 (volume : Measure Domain),
      ∀ i, WeakGradient univ (fun x => cutoffGradient χ q D x i) (H i) ∧ ‖H i‖ ≤ ‖g‖ := by
  intro g
  have hsG : HasCompactSupport (cutoffGradient χ q D) :=
    hsχ.isCompact.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (support_cutoffGradient_subset χ q D) (isClosed_tsupport χ))
  apply exists_second_derivatives (cutoffGradient_memLp_general hU hχ hsχ hχU hq hD)
    (weakGradient_cutoff hχ hsχ hχU hq hD hw)
    (fun i => hsG.comp_left (g := fun v : CoefficientFiber rank => v i) rfl) g
  apply congr_ae (localized_divergence hχ hsχ hχU hq hD hf hw hdiv) (EventuallyEq.refl _ _) _
  simpa only [domainMeasure, Measure.restrict_univ] using
    (localizedForcing_memLp hU hχ hsχ hχU hq hD hf).coeFn_toLp.symm

end
end YangMillsUniqueness.Spatial.WeakPoissonLocalization
