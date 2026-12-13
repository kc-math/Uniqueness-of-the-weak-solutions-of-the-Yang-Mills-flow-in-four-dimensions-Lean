import YangMillsUniqueness.Spatial.C2ThreeTensorImageInverse
import YangMillsUniqueness.Spatial.SmoothChartTwoFormCompatibility

/-! The SAME frozen two-form derivative transport decomposes into its
actual three-slot principal pull and BOTH Hessian-curvature terms.
Only the ORIGINAL IMAGE derivative class is recovered by the inverse. -/
namespace YangMillsUniqueness.Spatial.C2ThreeTensorDerivativeTransport
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment HilbertCurvature C2ChartCoefficients
open SmoothChartTwoFormH1
open scoped ENNReal Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}
abbrev Fiber (rank : ℕ) := C2ThreeTensorImageInverse.Fiber rank

def assemble (U : Set Domain) (C : Gradients rank U) : Lp (Fiber rank) 2 (domainMeasure U) :=
  HilbertArrayLp.assemble (domainMeasure U) 2 (fun i : Fin 4=>
    HilbertArrayLp.assemble (domainMeasure U) 2 (fun k : Fin 4=>C i k))

theorem assemble_ae (U : Set Domain) (C : Gradients rank U) :
    ∀ᵐ x ∂domainMeasure U,∀ i k,assemble U C x i k=C i k x := by
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure U) 2
      (fun i : Fin 4=>HilbertArrayLp.assemble (domainMeasure U) 2 (fun k : Fin 4=>C i k)),
    ae_all_iff.mpr (fun i : Fin 4=>HilbertArrayLp.assemble_ae (domainMeasure U) 2 (fun k : Fin 4=>C i k))] with x ho hi
  intro i k
  change assemble U C x=_ at ho
  rw [ho]
  change HilbertArrayLp.assemble (domainMeasure U) 2 (fun k : Fin 4=>C i k) x k=_
  rw [hi i]

theorem norm_assemble_sq (U : Set Domain) (C : Gradients rank U) :
    ‖assemble U C‖^2=∑ i : Fin 4,∑ k : Fin 4,‖C i k‖^2 := by
  unfold assemble
  rw [HilbertArrayLp.norm_assemble_two_sq]
  exact Finset.sum_congr rfl (fun i _=>HilbertArrayLp.norm_assemble_two_sq (domainMeasure U) (fun k : Fin 4=>C i k))

def lower (H : Hessian) (J : Jacobian) (F : TensorFiber rank) : Fiber rank :=
  WithLp.toLp 2 (fun i : Fin 4=>WithLp.toLp 2 (fun k : Fin 4=>WithLp.toLp 2 (fun j : Fin 4=>
    ∑ a : Fin 4,∑ b : Fin 4,(H i j a*J k b+J i a*H k j b) • F a b)))

@[simp] theorem lower_apply (H : Hessian) (J : Jacobian) (F : TensorFiber rank) (i k j : Fin 4) :
    lower H J F i k j=∑ a : Fin 4,∑ b : Fin 4,(H i j a*J k b+J i a*H k j b) • F a b := rfl

private def lowerLinear (H : Hessian) (J : Jacobian) : TensorFiber rank→ₗ[ℝ] Fiber rank where
  toFun := lower H J
  map_add' F Q := by
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro k
    apply PiLp.ext
    intro j
    simp only [lower_apply,PiLp.add_apply,smul_add,Finset.sum_add_distrib]
  map_smul' s F := by
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro k
    apply PiLp.ext
    intro j
    simp only [lower_apply,PiLp.smul_apply,Finset.smul_sum,RingHom.id_apply]
    exact Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>smul_comm _ _ _))

def lowerL (H : Hessian) (J : Jacobian) : TensorFiber rank→L[ℝ] Fiber rank :=
  (lowerLinear H J).toContinuousLinearMap

@[simp] theorem lowerL_apply (H : Hessian) (J : Jacobian) (F : TensorFiber rank) :
    lowerL H J F=lower H J F := rfl

theorem continuous_lowerL : Continuous (fun p : Hessian×Jacobian=>lowerL (rank := rank) p.1 p.2) := by
  apply continuous_clm_apply.mpr
  intro F
  change Continuous (fun p : Hessian×Jacobian=>lower p.1 p.2 F)
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4=>TensorFiber rank)).comp
  apply continuous_pi
  intro i
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4=>CoefficientFiber rank)).comp
  apply continuous_pi
  intro k
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4=>MatrixFiber rank)).comp
  apply continuous_pi
  intro j
  apply continuous_finsetSum
  intro a _
  apply continuous_finsetSum
  intro b _
  fun_prop

theorem component_decomposition (H : Hessian) (J : Jacobian) (F : TensorFiber rank)
    (C : Fiber rank) (i k j : Fin 4) :
    (∑ a : Fin 4,∑ b : Fin 4,((H i j a*J k b+J i a*H k j b) • F a b+
      ∑ d : Fin 4,(J i a*J k b*J j d) • C a b d))=
        lower H J F i k j+C2ThreeTensorImageInverse.action J C i k j := by
  rw [lower_apply,C2ThreeTensorImageInverse.action_explicit]
  simp only [Finset.sum_add_distrib]

variable (w : Window2)

def lowerField (x : Domain) : TensorFiber rank→L[ℝ] Fiber rank := lowerL (hessian w x) (jacobian w x)

theorem lowerField_continuousOn : ContinuousOn (lowerField (rank := rank) w) w.chart.source := by
  change ContinuousOn ((fun p : Hessian×Jacobian=>lowerL (rank := rank) p.1 p.2) ∘
    (fun x : Domain=>(hessian w x,jacobian w x))) w.chart.source
  exact (continuous_lowerL (rank := rank)).comp_continuousOn
    ((hessian_continuousOn w).prodMk (jacobian_continuousOn w))

variable {μ : Measure Domain} (hμ : w.toWindow.targetMeasure≤μ)

def lowerPull : Lp (TensorFiber rank) 2 μ→L[ℝ] Lp (Fiber rank) 2 w.sourceMeasure :=
  CompactChartOperator.pullL w.toWindow (lowerField w) (lowerField_continuousOn w) hμ 2 (by norm_num)

def lowerBound : ℝ := CompactChartOperator.bound w.toWindow (lowerField (rank := rank) w)*
  NonlinearChartLp.pullBound w.toWindow 2

theorem lowerBound_nonneg : 0 ≤ lowerBound (rank := rank) w :=
  mul_nonneg (CompactChartOperator.bound_nonneg _ _) ENNReal.toReal_nonneg

theorem norm_lowerPull_le (F : Lp (TensorFiber rank) 2 μ) :
    ‖lowerPull w hμ F‖ ≤ lowerBound (rank := rank) w*‖F‖ :=
  CompactChartOperator.norm_pullL_le w.toWindow (lowerField w) (lowerField_continuousOn w) hμ 2 (by norm_num) F

variable (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source)
    {b : Domain} {r : ℝ} (hw : w.toWindow.image⊆ball b r)
local notation "hm" => NonlinearChartSobolev.image_measure_le w.toWindow hw

def transported (F : Fields rank 2 (ball b r)) (C : Gradients rank (ball b r)) :
    Lp (Fiber rank) 2 w.sourceMeasure :=
  assemble w.U (SmoothChartTwoFormH1.derivatives w hSmooth hw F C)

theorem derivatives_eq (F : Fields rank 2 (ball b r)) (C : Gradients rank (ball b r)) :
    transported w hSmooth hw F C=
      lowerPull w hm (SmoothChartTwoFormCompatibility.tensor (ball b r) 2 F)+
        C2ThreeTensorImageInverse.principalPull w hm (assemble (ball b r) C) := by
  apply Lp.ext
  filter_upwards [assemble_ae w.U (SmoothChartTwoFormH1.derivatives w hSmooth hw F C),
    ae_all_iff.mpr (fun i : Fin 4=>ae_all_iff.mpr (fun k : Fin 4=>
      SmoothChartTwoFormCompatibility.derivatives_explicit w hSmooth hw F C i k)),
    CompactChartOperator.pullL_ae w.toWindow (lowerField w) (lowerField_continuousOn w) hm 2 (by norm_num)
      (SmoothChartTwoFormCompatibility.tensor (ball b r) 2 F),
    CompactChartOperator.pullL_ae w.toWindow (C2ThreeTensorImageInverse.principalField w)
      (C2ThreeTensorImageInverse.principalField_continuousOn w) hm 2 (by norm_num) (assemble (ball b r) C),
    (NonlinearChartRestriction.quasiFrom w.toWindow hm).ae
      (SmoothChartTwoFormCompatibility.tensor_ae (ball b r) 2 F),
    (NonlinearChartRestriction.quasiFrom w.toWindow hm).ae (assemble_ae (ball b r) C),
    Lp.coeFn_add (lowerPull w hm (SmoothChartTwoFormCompatibility.tensor (ball b r) 2 F))
      (C2ThreeTensorImageInverse.principalPull w hm (assemble (ball b r) C))] with x ht hd hl hp hf hc hs
  change lowerPull w hm (SmoothChartTwoFormCompatibility.tensor (ball b r) 2 F) x=_ at hl
  change C2ThreeTensorImageInverse.principalPull w hm (assemble (ball b r) C) x=_ at hp
  rw [hs]
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro k
  apply PiLp.ext
  intro j
  change assemble w.U (SmoothChartTwoFormH1.derivatives w hSmooth hw F C) x i k j=
    lowerPull w hm (SmoothChartTwoFormCompatibility.tensor (ball b r) 2 F) x i k j+
      C2ThreeTensorImageInverse.principalPull w hm (assemble (ball b r) C) x i k j
  rw [ht i k,hd i k,hl,hp]
  change (∑ z : Pair,((hessian w x i j z.1*jacobian w x k z.2+
      jacobian w x i z.1*hessian w x k j z.2) • F z.1 z.2 (NonlinearChartMeasure.point w.chart x)+
    ∑ d : Fin 4,(jacobian w x i z.1*jacobian w x k z.2*jacobian w x j d) •
      C z.1 z.2 (NonlinearChartMeasure.point w.chart x) d))=_
  simp only [Fintype.sum_prod_type]
  simp_rw [←hf,←hc]
  exact component_decomposition _ _ _ _ i k j

theorem imagePush_derivatives_sub_lower (F : Fields rank 2 (ball b r)) (C : Gradients rank (ball b r)) :
    C2ThreeTensorImageInverse.imagePush w
      (transported w hSmooth hw F C-
        lowerPull w hm (SmoothChartTwoFormCompatibility.tensor (ball b r) 2 F))=
      NonlinearChartRestriction.restrictL hm 2 (assemble (ball b r) C) := by
  rw [derivatives_eq w hSmooth hw F C,add_sub_cancel_left]
  exact C2ThreeTensorImageInverse.imagePush_principalPull w hm _

theorem norm_image_derivative_le (F : Fields rank 2 (ball b r)) (C : Gradients rank (ball b r)) :
    ‖NonlinearChartRestriction.restrictL hm 2 (assemble (ball b r) C)‖ ≤
      C2ThreeTensorImageInverse.imageBound (rank := rank) w*
        (‖transported w hSmooth hw F C‖+
          lowerBound (rank := rank) w*‖SmoothChartTwoFormCompatibility.tensor (ball b r) 2 F‖) := by
  rw [←imagePush_derivatives_sub_lower w hSmooth hw F C]
  exact (C2ThreeTensorImageInverse.norm_imagePush_le w _).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add_right (norm_lowerPull_le w hm _) _)) (C2ThreeTensorImageInverse.imageBound_nonneg w))

end
end YangMillsUniqueness.Spatial.C2ThreeTensorDerivativeTransport
