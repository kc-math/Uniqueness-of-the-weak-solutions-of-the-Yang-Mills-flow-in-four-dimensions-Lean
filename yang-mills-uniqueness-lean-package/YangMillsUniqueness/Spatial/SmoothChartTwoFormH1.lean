import YangMillsUniqueness.Spatial.SmoothChartTwoFormCoefficients

/-! Actual H1 two-form transport to a smooth chart window. Each of the
two covariant indices contributes a Jacobian. The SAME genuine weak
derivative is constructed by the scalar weak chain and product rules,
including the derivatives of both Jacobian factors. -/

namespace YangMillsUniqueness.Spatial.SmoothChartTwoFormH1
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment HilbertCurvature C2ChartCoefficients
open SmoothChartTwoFormCoefficients
open scoped ENNReal Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
abbrev Pair := Fin 4 × Fin 4
abbrev Fields (rank : ℕ) (p : ℝ≥0∞) (U : Set Domain) := Fin 4 → Fin 4 → Lp (MatrixFiber rank) p (domainMeasure U)
abbrev Gradients (rank : ℕ) (U : Set Domain) := Fin 4 → Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure U)
variable {rank : ℕ} (w : Window2) (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source)
    {c : Domain} {r : ℝ} (hw : w.toWindow.image⊆ball c r)

def component (p : ℝ≥0∞) [Fact (1≤p)] (hp : p≠(⊤ : ℝ≥0∞)) (i k a b : Fin 4) :
    Lp (MatrixFiber rank) p (domainMeasure (ball c r)) →L[ℝ] Lp (MatrixFiber rank) p w.sourceMeasure :=
  (CompactScalarGradient.multiply w.toWindow (coefficient w i k a b) (coefficient_smooth w hSmooth i k a b).continuousOn p).comp
    (NonlinearChartRestriction.pullFrom w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw) p hp)

def values (p : ℝ≥0∞) [Fact (1≤p)] (hp : p≠(⊤ : ℝ≥0∞)) (F : Fields rank p (ball c r)) (i k : Fin 4) :
    Lp (MatrixFiber rank) p w.sourceMeasure := ∑ z : Pair,component w hSmooth hw p hp i k z.1 z.2 (F z.1 z.2)

def derivativeTerm (F : Fields rank 2 (ball c r)) (D : Gradients rank (ball c r)) (i k a b : Fin 4) :
    Lp (CoefficientFiber rank) 2 w.sourceMeasure :=
  CompactScalarGradient.gradient w.toWindow (coefficient w i k a b) (coefficient_smooth w hSmooth i k a b)
    (NonlinearChartSobolev.valueL w.toWindow hw (F a b)) (NonlinearChartSobolev.gradientL w.toWindow hw (D a b))

def derivatives (F : Fields rank 2 (ball c r)) (D : Gradients rank (ball c r)) (i k : Fin 4) :
    Lp (CoefficientFiber rank) 2 w.sourceMeasure := ∑ z : Pair,derivativeTerm w hSmooth hw F D i k z.1 z.2

theorem component_ae (p : ℝ≥0∞) [Fact (1≤p)] (hp : p≠(⊤ : ℝ≥0∞)) (i k a b : Fin 4)
    (q : Lp (MatrixFiber rank) p (domainMeasure (ball c r))) : component w hSmooth hw p hp i k a b q =ᵐ[w.sourceMeasure]
      fun y => coefficient w i k a b y • q (NonlinearChartMeasure.point w.chart y) := by
  filter_upwards [CompactScalarGradient.multiply_ae w.toWindow (coefficient w i k a b)
      (coefficient_smooth w hSmooth i k a b).continuousOn p
      (NonlinearChartRestriction.pullFrom w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw) p hp q),
    NonlinearChartRestriction.pullFrom_ae w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw) p hp q] with y hm hPull
  change component w hSmooth hw p hp i k a b q y=_ at hm
  rw [hm,hPull]

theorem values_ae (p : ℝ≥0∞) [Fact (1≤p)] (hp : p≠(⊤ : ℝ≥0∞)) (F : Fields rank p (ball c r)) (i k : Fin 4) :
    values w hSmooth hw p hp F i k =ᵐ[w.sourceMeasure] fun y =>
      ∑ z : Pair,coefficient w i k z.1 z.2 y • F z.1 z.2 (NonlinearChartMeasure.point w.chart y) := by
  filter_upwards [HilbertArrayLp.lp_sum_ae w.sourceMeasure p Finset.univ
      (fun z : Pair => component w hSmooth hw p hp i k z.1 z.2 (F z.1 z.2)),
    ae_all_iff.mpr (fun z : Pair => component_ae w hSmooth hw p hp i k z.1 z.2 (F z.1 z.2))] with y hs hc
  change values w hSmooth hw p hp F i k y=_ at hs
  rw [hs]
  exact Finset.sum_congr rfl (fun z _ => hc z)

theorem derivativeTerm_ae (F : Fields rank 2 (ball c r)) (D : Gradients rank (ball c r)) (i k a b : Fin 4) :
    derivativeTerm w hSmooth hw F D i k a b =ᵐ[w.sourceMeasure] fun y => WithLp.toLp 2 (fun j : Fin 4 =>
      testDerivative (coefficient w i k a b) y j • F a b (NonlinearChartMeasure.point w.chart y)+
        coefficient w i k a b y • NonlinearChartDifferential.action (fderiv ℝ w.chart y)
          (D a b (NonlinearChartMeasure.point w.chart y)) j) := by
  filter_upwards [CompactScalarGradient.gradient_ae w.toWindow (coefficient w i k a b) (coefficient_smooth w hSmooth i k a b)
      (NonlinearChartSobolev.valueL w.toWindow hw (F a b)) (NonlinearChartSobolev.gradientL w.toWindow hw (D a b)),
    NonlinearChartSobolev.valueL_ae w.toWindow hw (F a b),NonlinearChartSobolev.gradientL_ae w.toWindow hw (D a b)] with y hg hq hD
  change derivativeTerm w hSmooth hw F D i k a b y=_ at hg
  rw [hg]
  apply PiLp.ext
  intro j
  simp only [WeakCutoff.cutoffGradient_apply,PiLp.toLp_apply,hq,hD]

theorem derivatives_ae (F : Fields rank 2 (ball c r)) (D : Gradients rank (ball c r)) (i k : Fin 4) :
    derivatives w hSmooth hw F D i k =ᵐ[w.sourceMeasure] fun y => WithLp.toLp 2 (fun j : Fin 4 =>
      ∑ z : Pair,(testDerivative (coefficient w i k z.1 z.2) y j • F z.1 z.2 (NonlinearChartMeasure.point w.chart y)+
        coefficient w i k z.1 z.2 y • NonlinearChartDifferential.action (fderiv ℝ w.chart y)
          (D z.1 z.2 (NonlinearChartMeasure.point w.chart y)) j)) := by
  filter_upwards [HilbertArrayLp.lp_sum_ae w.sourceMeasure 2 Finset.univ
      (fun z : Pair => derivativeTerm w hSmooth hw F D i k z.1 z.2),
    ae_all_iff.mpr (fun z : Pair => derivativeTerm_ae w hSmooth hw F D i k z.1 z.2)] with y hs hd
  change derivatives w hSmooth hw F D i k y=_ at hs
  rw [hs]
  apply PiLp.ext
  intro j
  have he := map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j)
    (fun z : Pair => derivativeTerm w hSmooth hw F D i k z.1 z.2 y) Finset.univ
  change (∑ z : Pair,derivativeTerm w hSmooth hw F D i k z.1 z.2 y) j=
    ∑ z : Pair,derivativeTerm w hSmooth hw F D i k z.1 z.2 y j at he
  change (∑ z : Pair,derivativeTerm w hSmooth hw F D i k z.1 z.2 y) j=_
  rw [he]
  exact Finset.sum_congr rfl (fun z _ => congrArg (fun v : CoefficientFiber rank => v j) (hd z))

theorem weakGradient_sum {κ : Type*} {U : Set Domain} (s : Finset κ)
    (q : κ → Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : κ → Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : ∀ z∈s,WeakGradient U (q z) (D z)) :
    WeakGradient U (∑ z∈s,q z : Lp (MatrixFiber rank) 2 (domainMeasure U))
      (∑ z∈s,D z : Lp (CoefficientFiber rank) 2 (domainMeasure U)) := by
  classical
  have h := WeakGradientLinearCalculus.sum s (fun z => (q z : Domain → MatrixFiber rank))
    (fun z => (D z : Domain → CoefficientFiber rank)) hw
  apply SmoothWeakGradient.weakGradient_congr h (HilbertArrayLp.lp_sum_ae (domainMeasure U) 2 s q).symm
  filter_upwards [HilbertArrayLp.lp_sum_ae (domainMeasure U) 2 s D] with x hx
  rw [hx]
  apply PiLp.ext
  intro i
  exact (map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i) (fun z => D z x) s).symm

theorem weakGradient (hr : 0<r) (F : Fields rank 2 (ball c r)) (D : Gradients rank (ball c r))
    (hD : ∀ a b,WeakGradient (ball c r) (F a b) (D a b)) (i k : Fin 4) :
    WeakGradient w.U (values w hSmooth hw 2 (by norm_num) F i k) (derivatives w hSmooth hw F D i k) :=
  weakGradient_sum Finset.univ _ _ (fun z _ => CompactScalarGradient.weakGradient w.toWindow
    (coefficient w i k z.1 z.2) (coefficient_smooth w hSmooth i k z.1 z.2)
    (NonlinearChartSobolev.valueL w.toWindow hw (F z.1 z.2)) (NonlinearChartSobolev.gradientL w.toWindow hw (D z.1 z.2))
    (NonlinearChartSobolev.weakGradient_pull w.toWindow hw hr (F z.1 z.2) (D z.1 z.2) (hD z.1 z.2)))

theorem norm_values_le (p : ℝ≥0∞) [Fact (1≤p)] (hp : p≠(⊤ : ℝ≥0∞)) (F : Fields rank p (ball c r)) (i k : Fin 4) :
    ‖values w hSmooth hw p hp F i k‖≤∑ z : Pair,
      (CompactScalarGradient.bound (V := MatrixFiber rank) w.toWindow (coefficient w i k z.1 z.2)*
        NonlinearChartLp.pullBound w.toWindow p)*‖F z.1 z.2‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro z _
  let q := NonlinearChartRestriction.pullFrom w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw) p hp (F z.1 z.2)
  have hm := CompactScalarGradient.norm_multiply_le w.toWindow (coefficient w i k z.1 z.2)
    (coefficient_smooth w hSmooth i k z.1 z.2).continuousOn p q
  have hb := mul_le_mul_of_nonneg_left
    (NonlinearChartRestriction.norm_pullFrom_le w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw) p hp (F z.1 z.2))
    (CompactScalarGradient.bound_nonneg (V := MatrixFiber rank) w.toWindow (coefficient w i k z.1 z.2))
  exact hm.trans (by simpa only [mul_assoc] using hb)

theorem norm_derivatives_le (F : Fields rank 2 (ball c r)) (D : Gradients rank (ball c r)) (i k : Fin 4) :
    ‖derivatives w hSmooth hw F D i k‖≤∑ z : Pair,∑ j : Fin 4,
      (CompactScalarGradient.bound (V := MatrixFiber rank) w.toWindow
          (fun y => testDerivative (coefficient w i k z.1 z.2) y j)*‖NonlinearChartSobolev.valueL w.toWindow hw (F z.1 z.2)‖+
        CompactScalarGradient.bound (V := MatrixFiber rank) w.toWindow (coefficient w i k z.1 z.2)*
          ‖CompactScalarGradient.project w.toWindow j (NonlinearChartSobolev.gradientL w.toWindow hw (D z.1 z.2))‖) := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro z _
  exact CompactScalarGradient.norm_gradient_le w.toWindow (coefficient w i k z.1 z.2)
    (coefficient_smooth w hSmooth i k z.1 z.2) _ _

end
end YangMillsUniqueness.Spatial.SmoothChartTwoFormH1
