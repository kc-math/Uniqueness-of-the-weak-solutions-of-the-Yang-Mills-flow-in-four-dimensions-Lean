import YangMillsUniqueness.Spatial.SmoothChartTwoFormH1

/-! The same transported H1 two-form agrees with the native actual
two-tensor pullback. Critical representatives and skewness are preserved.
The derivative formula explicitly retains its three-Jacobian principal
term and both Hessian contributions. -/

namespace YangMillsUniqueness.Spatial.SmoothChartTwoFormCompatibility
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment HilbertCurvature C2ChartCoefficients
open SmoothChartTwoFormCoefficients SmoothChartTwoFormH1
open scoped ENNReal Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ}

def tensor (U : Set Domain) (p : ℝ≥0∞) [Fact (1≤p)] (F : Fields rank p U) :
    Lp (TensorFiber rank) p (domainMeasure U) :=
  HilbertArrayLp.assemble (domainMeasure U) p (fun i : Fin 4 => HilbertArrayLp.assemble (domainMeasure U) p (fun k : Fin 4 => F i k))

theorem tensor_ae (U : Set Domain) (p : ℝ≥0∞) [Fact (1≤p)] (F : Fields rank p U) :
    ∀ᵐ x ∂domainMeasure U,∀ i k,tensor U p F x i k=F i k x := by
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure U) p
      (fun i : Fin 4 => HilbertArrayLp.assemble (domainMeasure U) p (fun k : Fin 4 => F i k)),
    ae_all_iff.mpr (fun i : Fin 4 => HilbertArrayLp.assemble_ae (domainMeasure U) p (fun k : Fin 4 => F i k))] with x ho hi
  intro i k
  change tensor U p F x=_ at ho
  rw [ho]
  change HilbertArrayLp.assemble (domainMeasure U) p (fun k : Fin 4 => F i k) x k=_
  rw [hi i]

variable (w : Window2) (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source)
    {c : Domain} {r : ℝ} (hw : w.toWindow.image⊆ball c r)

def nativePull (p : ℝ≥0∞) [Fact (1≤p)] (hp : p≠(⊤ : ℝ≥0∞)) :
    Lp (TensorFiber rank) p (domainMeasure (ball c r)) →L[ℝ] Lp (TensorFiber rank) p w.sourceMeasure :=
  CompactChartOperator.pullL w.toWindow (principalField w) (principalField_continuousOn w)
    (NonlinearChartSobolev.image_measure_le w.toWindow hw) p hp

theorem nativePull_two : nativePull (rank := rank) w hw 2 (by norm_num)=C2ChartOneForm.principalPull w hw := rfl

theorem tensor_values_eq (p : ℝ≥0∞) [Fact (1≤p)] (hp : p≠(⊤ : ℝ≥0∞)) (F : Fields rank p (ball c r)) :
    tensor w.U p (values w hSmooth hw p hp F)=nativePull w hw p hp (tensor (ball c r) p F) := by
  apply Lp.ext
  filter_upwards [tensor_ae w.U p (values w hSmooth hw p hp F),
    CompactChartOperator.pullL_ae w.toWindow (principalField w) (principalField_continuousOn w)
      (NonlinearChartSobolev.image_measure_le w.toWindow hw) p hp (tensor (ball c r) p F),
    (NonlinearChartRestriction.quasiFrom w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw)).ae
      (tensor_ae (ball c r) p F),
    ae_all_iff.mpr (fun i : Fin 4 => ae_all_iff.mpr (fun k : Fin 4 => values_ae w hSmooth hw p hp F i k))] with y ht hn hf hv
  change nativePull w hw p hp (tensor (ball c r) p F) y=_ at hn
  rw [hn]
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro k
  rw [ht i k,hv i k]
  change (∑ z : Pair,coefficient w i k z.1 z.2 y • F z.1 z.2 (NonlinearChartMeasure.point w.chart y))=
    ∑ a : Fin 4,∑ b : Fin 4,(jacobian w y i a*jacobian w y k b) • tensor (ball c r) p F (NonlinearChartMeasure.point w.chart y) a b
  simp only [Fintype.sum_prod_type,coefficient]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [hf a b]

theorem critical_compatible (F : Fields rank 2 (ball c r)) (Q : Fields rank 4 (ball c r))
    (hQ : ∀ a b,Q a b =ᵐ[domainMeasure (ball c r)] F a b) (i k : Fin 4) :
    values w hSmooth hw 4 (by norm_num) Q i k =ᵐ[w.sourceMeasure] values w hSmooth hw 2 (by norm_num) F i k := by
  have he := (NonlinearChartRestriction.quasiFrom w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw)).ae
    (ae_all_iff.mpr (fun a : Fin 4 => ae_all_iff.mpr (hQ a)))
  filter_upwards [values_ae w hSmooth hw 4 (by norm_num) Q i k,values_ae w hSmooth hw 2 (by norm_num) F i k,he] with y h4 h2 hq
  rw [h4,h2]
  exact Finset.sum_congr rfl (fun z _ => congrArg (fun v : MatrixFiber rank => coefficient w i k z.1 z.2 y • v) (hq z.1 z.2))

theorem values_skew (p : ℝ≥0∞) [Fact (1≤p)] (hp : p≠(⊤ : ℝ≥0∞)) (F : Fields rank p (ball c r))
    (hF : ∀ a b,F a b=-(F b a)) (i k : Fin 4) :
    values w hSmooth hw p hp F i k=-(values w hSmooth hw p hp F k i) := by
  have hs (a b : Fin 4) : ∀ᵐ x ∂domainMeasure (ball c r),F a b x=-(F b a x) := by
    rw [hF a b]
    exact Lp.coeFn_neg (F b a)
  have he := (NonlinearChartRestriction.quasiFrom w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hw)).ae
    (ae_all_iff.mpr (fun a : Fin 4 => ae_all_iff.mpr (hs a)))
  apply Lp.ext
  filter_upwards [values_ae w hSmooth hw p hp F i k,values_ae w hSmooth hw p hp F k i,
    Lp.coeFn_neg (values w hSmooth hw p hp F k i),he] with y hi hk hn hs
  rw [hn]
  change values w hSmooth hw p hp F i k y=-(values w hSmooth hw p hp F k i y)
  rw [hi,hk]
  let T : TensorFiber rank := WithLp.toLp 2 (fun a : Fin 4 => WithLp.toLp 2
    (fun b : Fin 4 => F a b (NonlinearChartMeasure.point w.chart y)))
  have hT : ∀ a b,T a b=-(T b a) := fun a b => hs a b
  have h := principal_skew (jacobian w y) T hT i k
  simpa only [principal_apply,T,PiLp.toLp_apply,Fintype.sum_prod_type,coefficient] using h

theorem derivatives_explicit (F : Fields rank 2 (ball c r)) (D : Gradients rank (ball c r)) (i k : Fin 4) :
    derivatives w hSmooth hw F D i k =ᵐ[w.sourceMeasure] fun y => WithLp.toLp 2 (fun j : Fin 4 =>
      ∑ z : Pair,((hessian w y i j z.1*jacobian w y k z.2+jacobian w y i z.1*hessian w y k j z.2) •
        F z.1 z.2 (NonlinearChartMeasure.point w.chart y)+
      ∑ d : Fin 4,(jacobian w y i z.1*jacobian w y k z.2*jacobian w y j d) •
        D z.1 z.2 (NonlinearChartMeasure.point w.chart y) d)) := by
  filter_upwards [derivatives_ae w hSmooth hw F D i k,ae_restrict_mem w.open_patch.measurableSet] with y hd hy
  rw [hd]
  apply PiLp.ext
  intro j
  simp only [PiLp.toLp_apply]
  apply Finset.sum_congr rfl
  intro z _
  rw [coefficient_derivative w hSmooth (w.patch_source hy)]
  change _+coefficient w i k z.1 z.2 y • (∑ d : Fin 4,jacobian w y j d •
    D z.1 z.2 (NonlinearChartMeasure.point w.chart y) d)=_
  simp only [coefficient,Finset.smul_sum,smul_smul]

end
end YangMillsUniqueness.Spatial.SmoothChartTwoFormCompatibility
