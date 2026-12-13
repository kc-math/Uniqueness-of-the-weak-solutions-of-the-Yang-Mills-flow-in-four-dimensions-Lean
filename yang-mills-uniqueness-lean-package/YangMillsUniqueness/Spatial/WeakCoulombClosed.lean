import YangMillsUniqueness.Spatial.WeakCoulombAlignment
import YangMillsUniqueness.Analysis.WeakTimeDerivative

/-!
# Weak normal Coulomb fields are closed under actual weak L2 limits

Every genuine Sobolev potential has an actual L2 gradient class. Testing
the given weak convergence against that class passes the complete weak
normal Coulomb identity, including boundary-sensitive potentials.
-/

namespace YangMillsUniqueness.Spatial.WeakCoulombClosed

noncomputable section
open MeasureTheory Geometry Filter Set WeakCoulombAlignment
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {rank : ℕ} {ι : Type*} (U : Set Domain)
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem of_weak_limit {l : Filter ι} [NeBot l]
    {a : ι → Lp (CoefficientFiber rank) 2 (domainMeasure U)}
    {a₀ : Lp (CoefficientFiber rank) 2 (domainMeasure U)}
    (hC : ∀ᶠ n in l, WeakNormalCoulomb U (a n))
    (hw : ∀ Z : Lp (CoefficientFiber rank) 2 (domainMeasure U),
      Tendsto (fun n => inner ℝ (a n) Z) l (𝓝 (inner ℝ a₀ Z))) : WeakNormalCoulomb U a₀ := by
  intro ψ Dψ htest _hint
  let Z := htest.gradient_memLp.toLp Dψ
  have hZ : Z =ᵐ[domainMeasure U] Dψ := MemLp.coeFn_toLp _
  have heq : (fun n => inner ℝ (a n) Z) =ᶠ[l] fun _ => (0 : ℝ) := by
    filter_upwards [hC] with n hn
    have hp : (fun x => inner ℝ (a n x) (Z x)) =ᵐ[domainMeasure U] fun x => inner ℝ (a n x) (Dψ x) :=
      hZ.mono (fun x hx => congrArg (inner ℝ (a n x)) hx)
    rw [L2.inner_def, integral_congr_ae hp]
    exact hn ψ Dψ htest ((L2.integrable_inner (a n) Z).congr hp)
  have hz : inner ℝ a₀ Z = 0 :=
    tendsto_nhds_unique (hw Z) ((tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ)) l (𝓝 0)).congr' heq.symm)
  rw [L2.inner_def] at hz
  have hp : (fun x => inner ℝ (a₀ x) (Dψ x)) =ᵐ[domainMeasure U] fun x => inner ℝ (a₀ x) (Z x) :=
    hZ.mono (fun x hx => congrArg (inner ℝ (a₀ x)) hx.symm)
  exact (integral_congr_ae hp).trans hz

theorem exists_bounded_weak_limit {l : Filter ι} [NeBot l]
    {a : ι → Lp (CoefficientFiber rank) 2 (domainMeasure U)} {M : ℝ}
    (hC : ∀ᶠ n in l, WeakNormalCoulomb U (a n))
    (hb : ∀ᶠ n in l, ‖a n‖ ≤ M) :
    ∃ a₀ : Lp (CoefficientFiber rank) 2 (domainMeasure U), ‖a₀‖ ≤ M ∧ WeakNormalCoulomb U a₀ ∧
      ∃ f : Filter ι, f.NeBot ∧ f ≤ l ∧
        ∀ Z : Lp (CoefficientFiber rank) 2 (domainMeasure U),
          Tendsto (fun n => inner ℝ (a n) Z) f (𝓝 (inner ℝ a₀ Z)) := by
  obtain ⟨a₀, ha, f, hf, hle, hw⟩ := HilbertWeakCompactness.exists_weak_limit_refinement hb
  letI : NeBot f := hf
  exact ⟨a₀, ha, of_weak_limit U (hC.filter_mono hle) hw, f, hf, hle, hw⟩

end
end YangMillsUniqueness.Spatial.WeakCoulombClosed
