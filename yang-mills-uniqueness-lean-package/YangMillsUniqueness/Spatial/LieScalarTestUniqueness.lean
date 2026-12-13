import YangMillsUniqueness.Spatial.CovariantCompactScalarTesting
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Compact scalar times proper-Lie constants determine an actual
Lie-valued L2 field. Projection proves that every test integral remains
in the same subspace; testing that integral against itself gives zero.
The genuine distributional fundamental lemma then proves uniqueness. -/

namespace YangMillsUniqueness.Spatial.LieScalarTestUniqueness
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain}

theorem integral_mem (L : Submodule ℝ (MatrixFiber rank)) (f : Domain → MatrixFiber rank)
    (hf : Integrable f (domainMeasure U)) (hL : ∀ᵐ x ∂domainMeasure U,f x∈L) :
    (∫ x,f x ∂domainMeasure U)∈L := by
  apply L.starProjection_eq_self_iff.mp
  calc
    _ = ∫ x,L.starProjection (f x) ∂domainMeasure U := (L.starProjection.integral_comp_comm hf).symm
    _ = ∫ x,f x ∂domainMeasure U := integral_congr_ae (hL.mono (fun _ hx => L.starProjection_eq_self_iff.mpr hx))

variable [IsFiniteMeasure (domainMeasure U)]

theorem zero_of_tests (hU : IsOpen U) (L : Submodule ℝ (MatrixFiber rank))
    (q : Lp (MatrixFiber rank) 2 (domainMeasure U)) (hq : ∀ᵐ x ∂domainMeasure U,q x∈L)
    (ht : ∀ (φ : Domain → ℝ),ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ⊆U →
      ∀ v∈L,(∫ x,φ x*inner ℝ (q x) v ∂domainMeasure U)=0) : q=0 := by
  have hi : Integrable q (domainMeasure U) := (Lp.memLp q).integrable (by norm_num)
  have hz : ∀ᵐ x ∂domainMeasure U,x∈U → q x=0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hi.locallyIntegrable.locallyIntegrableOn U)
    intro φ hφ hs hu
    have hp : MemLp φ ∞ (domainMeasure U) := hφ.continuous.memLp_top_of_hasCompactSupport hs _
    have hφq : Integrable (fun x => φ x • q x) (domainMeasure U) := hi.smul_of_top_right (φ := φ) hp
    let v : MatrixFiber rank := ∫ x,φ x • q x ∂domainMeasure U
    have hv : v∈L := integral_mem L _ hφq (hq.mono (fun _ hx => L.smul_mem _ hx))
    have he : inner ℝ v v=0 := by
      rw [show v=(∫ x,φ x • q x ∂domainMeasure U) from rfl,
        CovariantCompactScalarTesting.inner_integral _ hφq]
      simpa only [real_inner_smul_left] using ht φ hφ hs hu v hv
    have hn : ‖v‖^2=0 := by simpa only [real_inner_self_eq_norm_sq] using he
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  apply Lp.ext
  filter_upwards [hz,ae_restrict_mem hU.measurableSet,Lp.coeFn_zero (MatrixFiber rank) 2 (domainMeasure U)] with x hz hx he
  rw [hz hx,he]
  rfl

theorem coefficient_zero_of_tests (hU : IsOpen U) (L : Submodule ℝ (MatrixFiber rank))
    (q : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hq : ∀ᵐ x ∂domainMeasure U,∀ i,q x i∈L)
    (ht : ∀ (φ : Domain → ℝ),ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ⊆U →
      ∀ i,∀ v∈L,(∫ x,φ x*inner ℝ (q x i) v ∂domainMeasure U)=0) : q=0 := by
  have hz (i : Fin 4) : ∀ᵐ x ∂domainMeasure U,q x i=0 := by
    let P := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i
    let z := P.compLpL 2 (domainMeasure U) q
    have he : z =ᵐ[domainMeasure U] fun x => q x i := P.coeFn_compLpL q
    have hl : ∀ᵐ x ∂domainMeasure U,z x∈L := by
      filter_upwards [he,hq] with x he hq
      rw [he]
      exact hq i
    have hzero : z=0 := zero_of_tests hU L z hl (by
      intro φ hφ hs hu v hv
      calc
        _ = ∫ x,φ x*inner ℝ (q x i) v ∂domainMeasure U :=
          integral_congr_ae (he.mono (fun _ hx => by rw [hx]))
        _ = 0 := ht φ hφ hs hu i v hv)
    rw [hzero] at he
    filter_upwards [he,Lp.coeFn_zero (MatrixFiber rank) 2 (domainMeasure U)] with x he hz
    exact he.symm.trans hz
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hz,Lp.coeFn_zero (CoefficientFiber rank) 2 (domainMeasure U)] with x hz he
  rw [he]
  exact PiLp.ext hz

end
end YangMillsUniqueness.Spatial.LieScalarTestUniqueness
