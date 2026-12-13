import YangMillsUniqueness.Spatial.WeakBianchi
import YangMillsUniqueness.Spatial.SmoothChartTwoFormCompatibility
import YangMillsUniqueness.Spatial.CovariantCompactScalarTesting
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! An actual distributional Bianchi identity and genuine L2 ordinary
and covariant curvature derivatives imply the actual almost-everywhere
covariant cyclic identity. Compact scalar testing and the genuine
distributional fundamental lemma prove it, with all integrabilities. -/

namespace YangMillsUniqueness.Spatial.CovariantBianchiFromWeak
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open SmoothChartTwoFormH1
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]

theorem component_integrable (Q : Lp (CoefficientFiber rank) 2 (domainMeasure U)) (i : Fin 4) :
    Integrable (fun x => Q x i) (domainMeasure U) :=
  ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).comp_memLp' (Lp.memLp Q)).integrable (by norm_num)

theorem component_test_integrable (Q : Lp (CoefficientFiber rank) 2 (domainMeasure U)) (i : Fin 4)
    (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => φ x • Q x i) (domainMeasure U) :=
  (component_integrable Q i).smul_of_top_right (φ := φ) (hφ.continuous.memLp_top_of_hasCompactSupport hc _)

theorem cyclic (hU : IsOpen U) (a : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (F : Fields rank 2 U) (D C : Gradients rank U)
    (hw : ∀ i k,WeakGradient U (F i k) (D i k))
    (hC : ∀ i k,C i k =ᵐ[domainMeasure U] fun x => D i k x+WeakNeumannSolver.coefficientBracket (a x) (F i k x))
    (hB : WeakBianchi.Holds U a (SmoothChartTwoFormCompatibility.tensor U 2 F)) (i j k : Fin 4) :
    ∀ᵐ x ∂domainMeasure U,C j k x i+C k i x j+C i j x k=0 := by
  let f := fun x => C j k x i+C k i x j+C i j x k
  have hi : Integrable f (domainMeasure U) := ((component_integrable (C j k) i).add
    (component_integrable (C k i) j)).add (component_integrable (C i j) k)
  have hz : ∀ᵐ x ∂domainMeasure U,x∈U → f x=0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hi.locallyIntegrable.locallyIntegrableOn U)
    intro φ hφ hc hu
    have hφtop : MemLp φ (⊤ : ℝ≥0∞) (domainMeasure U) := hφ.continuous.memLp_top_of_hasCompactSupport hc _
    have hCt (u v p : Fin 4) : (∫ x,φ x • C u v x p ∂domainMeasure U)=
        (∫ x,φ x • D u v x p ∂domainMeasure U)+(∫ x,φ x • ⁅a x p,F u v x⁆ ∂domainMeasure U) := by
      have hcomm : Integrable (fun x => φ x • ⁅a x p,F u v x⁆) (domainMeasure U) :=
        (CovariantCompactScalarTesting.commutator_integrable a (F u v) p).smul_of_top_right (φ := φ) hφtop
      calc
        _ = ∫ x,(φ x • D u v x p+φ x • ⁅a x p,F u v x⁆) ∂domainMeasure U := by
          apply integral_congr_ae
          filter_upwards [hC u v] with x he
          rw [he]
          change φ x • (D u v x p+⁅a x p,F u v x⁆)=_
          rw [smul_add]
        _ = _ := integral_add (component_test_integrable (D u v) p φ hφ hc) hcomm
    have hFt (p u v : Fin 4) :
        (fun x => testDerivative φ x p • SmoothChartTwoFormCompatibility.tensor U 2 F x u v) =ᵐ[domainMeasure U]
          fun x => testDerivative φ x p • F u v x := by
      filter_upwards [SmoothChartTwoFormCompatibility.tensor_ae U 2 F] with x he
      rw [he u v]
    have hBt (p u v : Fin 4) :
        (fun x => φ x • ⁅a x p,SmoothChartTwoFormCompatibility.tensor U 2 F x u v⁆) =ᵐ[domainMeasure U]
          fun x => φ x • ⁅a x p,F u v x⁆ := by
      filter_upwards [SmoothChartTwoFormCompatibility.tensor_ae U 2 F] with x he
      rw [he u v]
    obtain ⟨_hfi,_hfj,_hfk,_hbi,_hbj,_hbk,hEq⟩ := hB φ hφ hc hu i j k
    rw [integral_congr_ae (hFt i j k),integral_congr_ae (hFt j k i),integral_congr_ae (hFt k i j),
      integral_congr_ae (hBt i j k),integral_congr_ae (hBt j k i),integral_congr_ae (hBt k i j),
      (hw j k φ hφ hc hu i).2.2,(hw k i φ hφ hc hu j).2.2,(hw i j φ hφ hc hu k).2.2] at hEq
    calc
      _ = (∫ x,φ x • C j k x i ∂domainMeasure U)+(∫ x,φ x • C k i x j ∂domainMeasure U)+
          (∫ x,φ x • C i j x k ∂domainMeasure U) := by
        change (∫ x,φ x • (C j k x i+C k i x j+C i j x k) ∂domainMeasure U)=_
        simp only [smul_add]
        have h₁ := component_test_integrable (C j k) i φ hφ hc
        have h₂ := component_test_integrable (C k i) j φ hφ hc
        have h₃ := component_test_integrable (C i j) k φ hφ hc
        exact (integral_add (h₁.add h₂) h₃).trans
          (congrArg (fun z : MatrixFiber rank => z+(∫ x,φ x • C i j x k ∂domainMeasure U)) (integral_add h₁ h₂))
      _ = ((∫ x,φ x • D j k x i ∂domainMeasure U)+(∫ x,φ x • D k i x j ∂domainMeasure U)+
            (∫ x,φ x • D i j x k ∂domainMeasure U))+
          ((∫ x,φ x • ⁅a x i,F j k x⁆ ∂domainMeasure U)+(∫ x,φ x • ⁅a x j,F k i x⁆ ∂domainMeasure U)+
            (∫ x,φ x • ⁅a x k,F i j x⁆ ∂domainMeasure U)) := by
        rw [hCt j k i,hCt k i j,hCt i j k]
        abel
      _ = ((∫ x,φ x • D j k x i ∂domainMeasure U)+(∫ x,φ x • D k i x j ∂domainMeasure U)+
            (∫ x,φ x • D i j x k ∂domainMeasure U))+
          (-(∫ x,φ x • D j k x i ∂domainMeasure U)+-(∫ x,φ x • D k i x j ∂domainMeasure U)+
            -(∫ x,φ x • D i j x k ∂domainMeasure U)) := by rw [←hEq]
      _ = 0 := by abel
  filter_upwards [hz,ae_restrict_mem hU.measurableSet] with x hz hx
  exact hz hx

theorem cyclic_all (hU : IsOpen U) (a : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (F : Fields rank 2 U) (D C : Gradients rank U)
    (hw : ∀ i k,WeakGradient U (F i k) (D i k))
    (hC : ∀ i k,C i k =ᵐ[domainMeasure U] fun x => D i k x+WeakNeumannSolver.coefficientBracket (a x) (F i k x))
    (hB : WeakBianchi.Holds U a (SmoothChartTwoFormCompatibility.tensor U 2 F)) :
    ∀ᵐ x ∂domainMeasure U,∀ i j k,C j k x i+C k i x j+C i j x k=0 :=
  ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun k => cyclic hU a F D C hw hC hB i j k)))

end
end YangMillsUniqueness.Spatial.CovariantBianchiFromWeak
