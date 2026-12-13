import YangMillsUniqueness.Spatial.SmoothMatrixMultiplier
import YangMillsUniqueness.Spatial.SobolevTraceLinear
import YangMillsUniqueness.Spatial.ProjectedWeakNeumann

/-! Fixed smooth matrix multiplication and conjugation are genuine
bounded LINEAR maps on the full ambient matrix H1 graph. The input may
be a difference of proper gauges, and need not itself be group-valued. -/
namespace YangMillsUniqueness.Spatial.SmoothMatrixH1GraphTransport
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakSobolevClosed SobolevTraceLinear
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ}

def transpose : Space rank c r→L[ℝ] Space rank c r :=
  (((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap).comp
    (((MatrixFiber.transposeL.compLpL 2 (domainMeasure (ball c r))).comp graphValue).prod
      (((mapCoefficientsCLM MatrixFiber.transposeL).compLpL 2 (domainMeasure (ball c r))).comp graphGradient))).codRestrict
    (weakGraph (ball c r)) (fun z=>(mem_weakGraph_iff _ _).mpr
      (ProjectedWeakNeumann.weakGradient_mapLp _ MatrixFiber.transposeL _ _ (weak_gradient z)))

theorem transpose_value_ae (z : Space rank c r) :
    graphValue (transpose c z)=ᵐ[domainMeasure (ball c r)] fun x=>MatrixFiber.transpose (graphValue z x) :=
  MatrixFiber.transposeL.coeFn_compLpL _

variable (hr : 0<r) (Q : Domain→MatrixFiber rank) (hQ : ContDiff ℝ (⊤ : ℕ∞) Q)

def rightValue : Space rank c r→L[ℝ] Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  (SmoothMatrixMultiplier.rightValue c r Q hQ.continuous).comp graphValue

def rightGradient : Space rank c r→L[ℝ] Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  (SmoothMatrixMultiplier.rightGradient c r Q hQ.continuous).comp graphGradient+
    (SmoothMatrixMultiplier.derivativeTerm c r Q (hQ.of_le (by simp))).comp graphValue

def right : Space rank c r→L[ℝ] Space rank c r :=
  (((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap).comp
    ((rightValue c Q hQ).prod (rightGradient c Q hQ))).codRestrict
    (weakGraph (ball c r)) (fun z=>(mem_weakGraph_iff _ _).mpr
      (SmoothMatrixMultiplier.weakGradient_product c hr Q hQ (graphValue z) (graphGradient z) (weak_gradient z)))

theorem right_value_ae (z : Space rank c r) :
    graphValue (right c hr Q hQ z)=ᵐ[domainMeasure (ball c r)] fun x=>graphValue z x*Q x :=
  SmoothMatrixMultiplier.rightValue_ae c r Q hQ.continuous (graphValue z)

def left : Space rank c r→L[ℝ] Space rank c r :=
  (transpose c).comp ((right c hr (fun x=>MatrixFiber.transpose (Q x))
    (MatrixFiber.transposeL.contDiff.comp hQ)).comp (transpose c))

theorem left_value_ae (z : Space rank c r) :
    graphValue (left c hr Q hQ z)=ᵐ[domainMeasure (ball c r)] fun x=>Q x*graphValue z x := by
  filter_upwards [transpose_value_ae c
    (right c hr (fun x=>MatrixFiber.transpose (Q x)) (MatrixFiber.transposeL.contDiff.comp hQ) (transpose c z)),
    right_value_ae c hr (fun x=>MatrixFiber.transpose (Q x)) (MatrixFiber.transposeL.contDiff.comp hQ) (transpose c z),
    transpose_value_ae c z] with x ho hr' hi
  change graphValue (left c hr Q hQ z) x=_ at ho
  rw [ho,hr',hi,MatrixFiber.transpose_mul,MatrixFiber.transpose_transpose,MatrixFiber.transpose_transpose]

def conjugate : Space rank c r→L[ℝ] Space rank c r :=
  (right c hr (fun x=>MatrixFiber.transpose (Q x)) (MatrixFiber.transposeL.contDiff.comp hQ)).comp
    (left c hr Q hQ)

theorem conjugate_value_ae (z : Space rank c r) :
    graphValue (conjugate c hr Q hQ z)=ᵐ[domainMeasure (ball c r)]
      fun x=>Q x*graphValue z x*MatrixFiber.transpose (Q x) := by
  filter_upwards [right_value_ae c hr (fun x=>MatrixFiber.transpose (Q x))
    (MatrixFiber.transposeL.contDiff.comp hQ) (left c hr Q hQ z),left_value_ae c hr Q hQ z] with x ho hi
  change graphValue (conjugate c hr Q hQ z) x=_ at ho
  rw [ho,hi]

theorem norm_conjugate_difference_le (z w : Space rank c r) :
    ‖conjugate c hr Q hQ z-conjugate c hr Q hQ w‖≤‖conjugate c hr Q hQ‖*‖z-w‖ := by
  rw [←map_sub]
  exact (conjugate c hr Q hQ).le_opNorm _

theorem conjugate_tendsto {z : ℕ→Space rank c r} {w : Space rank c r}
    (hz : Tendsto z atTop (𝓝 w)) : Tendsto (fun n=>conjugate c hr Q hQ (z n)) atTop
      (𝓝 (conjugate c hr Q hQ w)) := ((conjugate c hr Q hQ).continuous.tendsto w).comp hz

end
end YangMillsUniqueness.Spatial.SmoothMatrixH1GraphTransport
