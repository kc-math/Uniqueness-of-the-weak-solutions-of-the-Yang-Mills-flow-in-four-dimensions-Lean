import YangMillsUniqueness.Spatial.CompactWeakZeroExtension
import YangMillsUniqueness.Spatial.BoundedCompactOneFormApproximation
import YangMillsUniqueness.Spatial.HilbertArrayRestriction

/-! Genuine compact smooth bounded Lie one-form approximations on any
open finite-volume Euclidean domain. The input is the local weak pair;
its global extension and derivative support are derived. -/

namespace YangMillsUniqueness.Spatial.LocalBoundedOneFormApproximation
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment HilbertCurvature
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U K : Set Domain} [IsFiniteMeasure (domainMeasure U)]

theorem exists_approximation (G : ClosedMatrixGroup rank)
    (q : Fin 4 → Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : ∀ i, WeakGradient U (q i) (D i)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i, ∀ᵐ x ∂domainMeasure U, ‖q i x‖ ≤ C)
    (hl : ∀ i, ∀ᵐ x ∂domainMeasure U, q i x ∈ G.lie)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hs : ∀ i, ∀ᵐ x ∂domainMeasure U, x ∉ K → q i x = 0) :
    ∃ (f : ℕ → Domain → CoefficientFiber rank)
      (Q : ℕ → Lp (CoefficientFiber rank) 2 (domainMeasure U))
      (Dn : ℕ → Lp (TensorFiber rank) 2 (domainMeasure U)),
      (∀ n i, ContDiff ℝ (⊤ : ℕ∞) (fun x => f n x i)) ∧
      (∀ n x, ‖f n x‖ ≤ 2*C) ∧ (∀ n x i, f n x i ∈ G.lie) ∧
      (∀ n, HasCompactSupport (f n)) ∧ (∀ n, tsupport (f n) ⊆ U) ∧
      (∀ n, Q n =ᵐ[domainMeasure U] f n) ∧
      (∀ n, Dn n =ᵐ[domainMeasure U] fun x => WithLp.toLp 2 (fun i : Fin 4 =>
        WithLp.toLp 2 (fun j : Fin 4 => fderiv ℝ (fun y => f n y i) x (EuclideanSpace.single j 1)))) ∧
      Tendsto Q atTop (𝓝 (HilbertArrayLp.assemble (domainMeasure U) 2 q)) ∧
      Tendsto Dn atTop (𝓝 (HilbertArrayLp.assemble (domainMeasure U) 2 D)) := by
  let qe := fun i => L2ZeroExtension.extend volume U hU.measurableSet (q i)
  let de := fun i => L2ZeroExtension.extend volume U hU.measurableSet (D i)
  obtain ⟨f,Q,Dn,hf,hb',hl',hc,hu,hq,hd,hQt,hDt⟩ :=
    BoundedCompactOneFormApproximation.exists_approximation G qe de
      (fun i => CompactWeakZeroExtension.weakGradient hU hK.isClosed hKU (q i) (D i) (hw i) (hs i)) hC
      (fun i => L2ZeroExtension.norm_le volume U hU.measurableSet (q i) hC (hb i))
      (fun i => L2ZeroExtension.submodule_mem volume U hU.measurableSet G.lie (q i) (hl i))
      hK hU hKU (fun i => L2ZeroExtension.support volume U hU.measurableSet (q i) (hs i))
  let Rq := LpToLpRestrictCLM Domain (CoefficientFiber rank) ℝ volume 2 U
  let Rd := LpToLpRestrictCLM Domain (TensorFiber rank) ℝ volume 2 U
  have hv : Tendsto (fun n => Rq (Q n)) atTop (𝓝 (HilbertArrayLp.assemble (domainMeasure U) 2 q)) := by
    have ht := (Rq.continuous.tendsto (HilbertArrayLp.assemble volume 2 qe)).comp hQt
    rwa [HilbertArrayRestriction.restrict_assemble_extend] at ht
  have hg : Tendsto (fun n => Rd (Dn n)) atTop (𝓝 (HilbertArrayLp.assemble (domainMeasure U) 2 D)) := by
    have ht := (Rd.continuous.tendsto (HilbertArrayLp.assemble volume 2 de)).comp hDt
    rwa [HilbertArrayRestriction.restrict_assemble_extend] at ht
  exact ⟨f,fun n => Rq (Q n),fun n => Rd (Dn n),hf,hb',hl',hc,hu,
    fun n => (LpToLpRestrictCLM_coeFn ℝ U (Q n)).trans (ae_restrict_of_ae (hq n)),
    fun n => (LpToLpRestrictCLM_coeFn ℝ U (Dn n)).trans (ae_restrict_of_ae (hd n)),hv,hg⟩

end
end YangMillsUniqueness.Spatial.LocalBoundedOneFormApproximation
