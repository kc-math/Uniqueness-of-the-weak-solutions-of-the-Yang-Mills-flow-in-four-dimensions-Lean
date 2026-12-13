import YangMillsUniqueness.Spatial.SmallCoulombRepresentative
import YangMillsUniqueness.Spatial.WeakCoulombClosed
import YangMillsUniqueness.Analysis.CauchyComparison

/-!
# Construction of a small Coulomb H1 limit from curvature convergence

Pairwise curvature estimates make the actual L2 values, full L2 weak
derivatives and critical L4 classes Cauchy. Completeness constructs all
three limits. Closed distributional derivatives and boundary tests then
produce an actual normal Coulomb representative with the prescribed
curvature. The target is not assumed to have any Sobolev regularity.
-/

namespace YangMillsUniqueness.Spatial.SmallCoulombClosure

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace HilbertCurvature CoulombBallSobolev
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}

/-- Uniform branch smallness supplies the two-connection absorption margin. -/
theorem pairwise_small {ρ a b : ℝ} (hρ : 8*criticalConstant*ρ ≤ 1)
    (ha : a ≤ ρ) (hb : b ≤ ρ) : 4*criticalConstant*(a+b) ≤ 1 := by
  calc
    4*criticalConstant*(a+b) ≤ 4*criticalConstant*(ρ+ρ) :=
      mul_le_mul_of_nonneg_left (add_le_add ha hb) (mul_nonneg (by norm_num) criticalConstant_nonneg)
    _ = 8*criticalConstant*ρ := by ring
    _ ≤ 1 := hρ

/-- Existence and strong graph convergence are proved from the actual
curvatures of the chosen small Sobolev representatives. -/
theorem exists_limit_of_curvature (hr : 0 < r)
    (A : ℕ → Representative (rank := rank) c r) {ρ : ℝ}
    (hb : ∀ n, ‖(A n).four‖ ≤ ρ) (hρ : 8*criticalConstant*ρ ≤ 1)
    (F₀ : Lp (TensorFiber rank) 2 (domainMeasure (ball c r)))
    (hF : Tendsto (fun n => (A n).curvature) atTop (𝓝 F₀)) :
    ∃ A₀ : Representative (rank := rank) c r,
      ‖A₀.four‖ ≤ ρ ∧ A₀.curvature = F₀ ∧
      Tendsto (fun n => (A n).two) atTop (𝓝 A₀.two) ∧
      Tendsto (fun n => (A n).tensor) atTop (𝓝 A₀.tensor) ∧
      Tendsto (fun n => (A n).four) atTop (𝓝 A₀.four) ∧
      Tendsto (fun n => (A n).graph) atTop (𝓝 A₀.graph) := by
  have hpair (m n : ℕ) := (A m).difference_bounds hr (A n) (pairwise_small hρ (hb m) (hb n))
  have hU : CauchySeq (fun n => (A n).two) := by
    apply CauchyComparison.of_dist_le_mul (show 0 ≤ 16*r by positivity) _ hF.cauchySeq
    intro m n
    simpa only [dist_eq_norm] using (hpair m n).2.1
  have hT : CauchySeq (fun n => (A n).tensor) := by
    apply CauchyComparison.of_dist_le_mul (show (0 : ℝ) ≤ 2 by norm_num) _ hF.cauchySeq
    intro m n
    simpa only [dist_eq_norm] using (hpair m n).1
  have hV : CauchySeq (fun n => (A n).four) := by
    apply CauchyComparison.of_dist_le_mul
      (show 0 ≤ 2*criticalConstant from mul_nonneg (by norm_num) criticalConstant_nonneg) _ hF.cauchySeq
    intro m n
    simpa only [dist_eq_norm] using (hpair m n).2.2
  obtain ⟨u₀, hu⟩ := cauchySeq_tendsto_of_complete hU
  obtain ⟨T₀, hT₀⟩ := cauchySeq_tendsto_of_complete hT
  obtain ⟨a₀, ha₀⟩ := cauchySeq_tendsto_of_complete hV
  let q₀ : Values (rank := rank) c r := fun i => WeakSobolevClosed.coefficientProjection (ball c r) i u₀
  let P (i : Fin 4) : Lp (TensorFiber rank) 2 (domainMeasure (ball c r)) →L[ℝ]
      Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i).compLpL 2 (domainMeasure (ball c r))
  let D₀ : Gradients (rank := rank) c r := fun i => P i T₀
  have hq (i : Fin 4) : Tendsto (fun n => (A n).values i) atTop (𝓝 (q₀ i)) := by
    have hp (n : ℕ) : WeakSobolevClosed.coefficientProjection (ball c r) i (A n).two = (A n).values i :=
      HilbertArrayLp.project_assemble _ 2 (A n).values i
    simpa only [Function.comp_def, hp] using
      ((WeakSobolevClosed.coefficientProjection (ball c r) i).continuous.tendsto u₀).comp hu
  have hD (i : Fin 4) : Tendsto (fun n => (A n).gradient i) atTop (𝓝 (D₀ i)) := by
    have hp (n : ℕ) : P i (A n).tensor = (A n).gradient i :=
      HilbertArrayLp.project_assemble _ 2 (A n).gradient i
    simpa only [Function.comp_def, hp] using ((P i).continuous.tendsto T₀).comp hT₀
  have hw (i : Fin 4) : WeakGradient (ball c r) (q₀ i) (D₀ i) :=
    WeakSobolevClosed.weakGradient_of_L2_tendsto (ball c r)
      (fun n => (A n).values i) (fun n => (A n).gradient i)
      (fun n => (A n).weak_gradient i) (hq i) (hD i)
  have hv : Tendsto (fun n => (A n).two) atTop (𝓝 (valueTwo q₀)) :=
    HilbertArrayLp.tendsto_assemble _ 2 hq
  have hg : Tendsto (fun n => (A n).tensor) atTop (𝓝 (gradientTensor D₀)) :=
    HilbertArrayLp.tendsto_assemble _ 2 hD
  have hembed : FiniteMeasureLp.fourToTwo (domainMeasure (ball c r)) a₀ = valueTwo q₀ := by
    have hh := ((FiniteMeasureLp.fourToTwo (domainMeasure (ball c r))).continuous.tendsto a₀).comp ha₀
    simp only [Function.comp_def, Representative.fourToTwo] at hh
    exact tendsto_nhds_unique hh hv
  have hae : a₀ =ᵐ[domainMeasure (ball c r)] coefficientField q₀ := by
    have he := FiniteMeasureLp.fourToTwo_ae (domainMeasure (ball c r)) a₀
    rw [hembed] at he
    exact he.symm.trans (valueTwo_ae q₀)
  have hCtwo : WeakNormalCoulomb (ball c r) (valueTwo q₀) := by
    apply WeakCoulombClosed.of_weak_limit (ball c r) (a := fun n : ℕ => (A n).two) (l := atTop)
    · exact Eventually.of_forall fun n => WeakCoulombSubtraction.weakNormalCoulomb_congr
        (A n).coulomb (A n).two_ae.symm
    · intro Z
      exact hv.inner tendsto_const_nhds
  have hC : WeakNormalCoulomb (ball c r) (coefficientField q₀) :=
    WeakCoulombSubtraction.weakNormalCoulomb_congr hCtwo (valueTwo_ae q₀)
  let A₀ : Representative (rank := rank) c r := ⟨q₀, D₀, a₀, hw, hae, hC⟩
  have hcurv : A₀.curvature = F₀ :=
    tendsto_nhds_unique (WeakConnectionSobolev.tendsto_curvature ha₀ hD) hF
  refine ⟨A₀, le_of_tendsto' ha₀.norm hb, hcurv, hv, hg, ha₀, ?_⟩
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.tendsto _).comp
    (hv.prodMk_nhds hg)

end
end YangMillsUniqueness.Spatial.SmallCoulombClosure
