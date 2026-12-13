import YangMillsUniqueness.Gauge.WeakCovariantGauge
import YangMillsUniqueness.Spatial.SkewLieProjection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Genuine compact scalar-times-constant matrix testing of an actual
L2 covariant gradient. Holder supplies every commutator integral and
skew adjointness gives the covariant integration-by-parts sign. -/

namespace YangMillsUniqueness.Spatial.CovariantCompactScalarTesting
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment WeakNeumannSolver
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 := by
  convert Reuse.LpCommutator.holderTriple_double 1 using 1 <;> norm_num
variable {rank : ℕ} {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]

omit [IsFiniteMeasure (domainMeasure U)] in
theorem inner_integral (f : Domain → MatrixFiber rank) (hf : Integrable f (domainMeasure U))
    (v : MatrixFiber rank) :
    inner ℝ (∫ x,f x ∂domainMeasure U) v=∫ x,inner ℝ (f x) v ∂domainMeasure U := by
  simpa only [innerSL_apply_apply, real_inner_comm] using ((innerSL ℝ v).integral_comp_comm hf).symm

omit [IsFiniteMeasure (domainMeasure U)] in
theorem inner_integrable (f : Domain → MatrixFiber rank) (hf : Integrable f (domainMeasure U))
    (v : MatrixFiber rank) : Integrable (fun x => inner ℝ (f x) v) (domainMeasure U) := by
  simpa only [innerSL_apply_apply, real_inner_comm] using (innerSL ℝ v).integrable_comp hf

theorem algebra (a q v : MatrixFiber rank) (h d : ℝ) (ha : MatrixFiber.transpose a = -a) :
    inner ℝ q (d • v+⁅a,h • v⁆)=d*inner ℝ q v-h*inner ℝ ⁅a,q⁆ v := by
  have hb := SkewLieProjection.inner_commutator_skew a q v ha
  have hc : inner ℝ q ⁅a,v⁆ = -inner ℝ ⁅a,q⁆ v := by linarith
  have hs : ⁅a,h • v⁆ = h • ⁅a,v⁆ := by
    simp only [Ring.lie_def, Reuse.mul_real_smul, Reuse.real_smul_mul, smul_sub]
  simp only [hs,inner_add_right,real_inner_smul_right,hc]
  ring

theorem commutator_integrable (a : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (q : Lp (MatrixFiber rank) 2 (domainMeasure U)) (i : Fin 4) :
    Integrable (fun x => ⁅a x i,q x⁆) (domainMeasure U) :=
  ((Reuse.realCommutator (V := MatrixFiber rank)).memLp_of_bilin 1
    ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).comp_memLp' (Lp.memLp a))
    (Lp.memLp q)).integrable (by norm_num)

theorem tested (a : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (q : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (C : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hC : Gauge.WeakCovariantGauge.HasCovariantGradient U a q C)
    (ha : ∀ᵐ x ∂domainMeasure U,∀ i,MatrixFiber.transpose (a x i) = -a x i)
    (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ) (hU : tsupport φ⊆U)
    (i : Fin 4) (v : MatrixFiber rank) :
    Integrable (fun x => inner ℝ (q x) (testDerivative φ x i • v+⁅a x i,φ x • v⁆)) (domainMeasure U) ∧
    Integrable (fun x => φ x*inner ℝ (C x i) v) (domainMeasure U) ∧
    (∫ x,inner ℝ (q x) (testDerivative φ x i • v+⁅a x i,φ x • v⁆) ∂domainMeasure U)=
      -(∫ x,φ x*inner ℝ (C x i) v ∂domainMeasure U) := by
  have ht := hC φ hφ hs hU i
  have hφtop : MemLp φ ∞ (domainMeasure U) := hφ.continuous.memLp_top_of_hasCompactSupport hs _
  have hbracket : Integrable (fun x => ⁅a x i,q x⁆) (domainMeasure U) := commutator_integrable a q i
  have hB : Integrable (fun x => φ x • ⁅a x i,q x⁆) (domainMeasure U) :=
    hbracket.smul_of_top_right (φ := φ) hφtop
  have hCi : Integrable (fun x => C x i) (domainMeasure U) :=
    ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).comp_memLp' (Lp.memLp C)).integrable (by norm_num)
  have hCφ : Integrable (fun x => φ x • C x i) (domainMeasure U) :=
    hCi.smul_of_top_right (φ := φ) hφtop
  have hDreal : Integrable (fun x => testDerivative φ x i*inner ℝ (q x) v) (domainMeasure U) := by
    simpa only [real_inner_smul_left] using inner_integrable _ ht.1 v
  have hBreal : Integrable (fun x => φ x*inner ℝ ⁅a x i,q x⁆ v) (domainMeasure U) := by
    simpa only [real_inner_smul_left] using inner_integrable _ hB v
  have hCreal : Integrable (fun x => φ x*inner ℝ (C x i) v) (domainMeasure U) := by
    simpa only [real_inner_smul_left] using inner_integrable _ hCφ v
  have he : (fun x => inner ℝ (q x) (testDerivative φ x i • v+⁅a x i,φ x • v⁆)) =ᵐ[domainMeasure U]
      fun x => testDerivative φ x i*inner ℝ (q x) v-φ x*inner ℝ ⁅a x i,q x⁆ v :=
    ha.mono (fun x hx => algebra (a x i) (q x) v (φ x) (testDerivative φ x i) (hx i))
  have hEq := ht.2.2
  change (∫ x,testDerivative φ x i • q x ∂domainMeasure U)=
    -(∫ x,φ x • (C x i-⁅a x i,q x⁆) ∂domainMeasure U) at hEq
  simp only [smul_sub] at hEq
  rw [integral_sub hCφ hB] at hEq
  have hPair := congrArg (fun z : MatrixFiber rank => inner ℝ z v) hEq
  dsimp only at hPair
  rw [inner_neg_left,inner_sub_left,inner_integral _ ht.1 v,
    inner_integral _ hCφ v,inner_integral _ hB v] at hPair
  simp only [real_inner_smul_left] at hPair
  refine ⟨(hDreal.sub hBreal).congr he.symm,hCreal,?_⟩
  rw [integral_congr_ae he,integral_sub hDreal hBreal]
  linarith

end
end YangMillsUniqueness.Spatial.CovariantCompactScalarTesting
