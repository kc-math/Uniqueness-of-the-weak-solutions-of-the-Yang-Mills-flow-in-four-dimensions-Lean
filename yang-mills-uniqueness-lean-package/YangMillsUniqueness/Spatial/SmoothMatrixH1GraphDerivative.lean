import YangMillsUniqueness.Spatial.SmoothMatrixH1GraphTransport
import YangMillsUniqueness.Spatial.SobolevTraceTransport

/-! Full derivative identities of the ALREADY constructed ambient H1
operators. No value-to-gradient compatibility premise is added. -/
namespace YangMillsUniqueness.Spatial.SmoothMatrixH1GraphDerivative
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

theorem transpose_gradient_ae (z : Space rank c r) :
    ∀ᵐ x ∂domainMeasure (ball c r),∀ i : Fin 4,
      graphGradient (SmoothMatrixH1GraphTransport.transpose c z) x i=
        MatrixFiber.transpose (graphGradient z x i) := by
  filter_upwards [(mapCoefficientsCLM MatrixFiber.transposeL).coeFn_compLpL (graphGradient z)] with x hx
  intro i
  exact congrArg (fun D : CoefficientFiber rank=>D i) hx

private theorem gradient_congr_ae (z w : Space rank c r) (he : z=w) :
    ∀ᵐ x ∂domainMeasure (ball c r),∀ i : Fin 4,graphGradient z x i=graphGradient w x i :=
  Eventually.of_forall (fun x i=>congrArg (fun v : Space rank c r=>graphGradient v x i) he)

private theorem transpose_algebra (D q Q P : MatrixFiber rank) :
    MatrixFiber.transpose (MatrixFiber.transpose D*MatrixFiber.transpose Q+
      MatrixFiber.transpose q*MatrixFiber.transpose P)=P*q+Q*D := by
  simp only [MatrixFiber.transpose_add,MatrixFiber.transpose_mul,MatrixFiber.transpose_transpose]
  abel

private theorem conjugate_algebra (D q Q P : MatrixFiber rank) :
    (P*q+Q*D)*MatrixFiber.transpose Q+(Q*q)*MatrixFiber.transpose P=
      P*q*MatrixFiber.transpose Q+Q*D*MatrixFiber.transpose Q+Q*q*MatrixFiber.transpose P := by
  noncomm_ring

variable (hr : 0<r) (Q : Domain→MatrixFiber rank) (hQ : ContDiff ℝ (⊤ : ℕ∞) Q)

theorem right_gradient_ae (z : Space rank c r) :
    ∀ᵐ x ∂domainMeasure (ball c r),∀ i : Fin 4,
      graphGradient (SmoothMatrixH1GraphTransport.right c hr Q hQ z) x i=
        graphGradient z x i*Q x+graphValue z x*BallPoincare.coordinateGradient Q x i :=
  SmoothMatrixMultiplier.productGradient_ae c r Q (hQ.of_le (by simp)) (graphValue z) (graphGradient z)

include hQ in
private theorem transpose_coordinate_gradient (x : Domain) (i : Fin 4) :
    BallPoincare.coordinateGradient (fun y=>MatrixFiber.transpose (Q y)) x i=
      MatrixFiber.transpose (BallPoincare.coordinateGradient Q x i) :=
  congrArg (fun D : CoefficientFiber rank=>D i)
    (SobolevTraceTransport.coordinateGradient_map MatrixFiber.transposeL Q (hQ.of_le (by simp)) x)

private theorem left_apply (z : Space rank c r) :
    SmoothMatrixH1GraphTransport.left c hr Q hQ z=
      SmoothMatrixH1GraphTransport.transpose c
        (SmoothMatrixH1GraphTransport.right c hr (fun x=>MatrixFiber.transpose (Q x))
          (MatrixFiber.transposeL.contDiff.comp hQ) (SmoothMatrixH1GraphTransport.transpose c z)) :=
  (ContinuousLinearMap.comp_apply (SmoothMatrixH1GraphTransport.transpose c)
    ((SmoothMatrixH1GraphTransport.right c hr (fun x=>MatrixFiber.transpose (Q x))
      (MatrixFiber.transposeL.contDiff.comp hQ)).comp (SmoothMatrixH1GraphTransport.transpose c)) z).trans
        (congrArg (SmoothMatrixH1GraphTransport.transpose c)
          (ContinuousLinearMap.comp_apply (SmoothMatrixH1GraphTransport.right c hr
            (fun x=>MatrixFiber.transpose (Q x)) (MatrixFiber.transposeL.contDiff.comp hQ))
            (SmoothMatrixH1GraphTransport.transpose c) z))

private theorem conjugate_apply (z : Space rank c r) :
    SmoothMatrixH1GraphTransport.conjugate c hr Q hQ z=
      SmoothMatrixH1GraphTransport.right c hr (fun x=>MatrixFiber.transpose (Q x))
        (MatrixFiber.transposeL.contDiff.comp hQ) (SmoothMatrixH1GraphTransport.left c hr Q hQ z) :=
  ContinuousLinearMap.comp_apply (SmoothMatrixH1GraphTransport.right c hr (fun x=>MatrixFiber.transpose (Q x))
    (MatrixFiber.transposeL.contDiff.comp hQ)) (SmoothMatrixH1GraphTransport.left c hr Q hQ) z

theorem left_gradient_ae (z : Space rank c r) :
    ∀ᵐ x ∂domainMeasure (ball c r),∀ i : Fin 4,
      graphGradient (SmoothMatrixH1GraphTransport.left c hr Q hQ z) x i=
        BallPoincare.coordinateGradient Q x i*graphValue z x+Q x*graphGradient z x i := by
  let QT := fun x=>MatrixFiber.transpose (Q x)
  have hQT : ContDiff ℝ (⊤ : ℕ∞) QT := MatrixFiber.transposeL.contDiff.comp hQ
  let zt := SmoothMatrixH1GraphTransport.transpose c z
  let zr := SmoothMatrixH1GraphTransport.right c hr QT hQT zt
  filter_upwards [gradient_congr_ae c (SmoothMatrixH1GraphTransport.left c hr Q hQ z)
      (SmoothMatrixH1GraphTransport.transpose c zr) (left_apply c hr Q hQ z),
    transpose_gradient_ae c zr,right_gradient_ae c hr QT hQT zt,
    transpose_gradient_ae c z,SmoothMatrixH1GraphTransport.transpose_value_ae c z] with x he ho hm hi hv
  intro i
  have hmid : graphGradient zr x i=
      MatrixFiber.transpose (graphGradient z x i)*MatrixFiber.transpose (Q x)+
        MatrixFiber.transpose (graphValue z x)*MatrixFiber.transpose (BallPoincare.coordinateGradient Q x i) :=
    (hm i).trans (congrArg₂ (·+·)
      (congrArg (fun D : MatrixFiber rank=>D*MatrixFiber.transpose (Q x)) (hi i))
      (congrArg₂ (·*·) hv (transpose_coordinate_gradient Q hQ x i)))
  exact (he i).trans ((ho i).trans ((congrArg MatrixFiber.transpose hmid).trans
    (transpose_algebra _ _ _ _)))

/-- Every differentiated factor is retained in the SAME existing H1 graph. -/
theorem conjugate_gradient_ae (z : Space rank c r) :
    ∀ᵐ x ∂domainMeasure (ball c r),∀ i : Fin 4,
      graphGradient (SmoothMatrixH1GraphTransport.conjugate c hr Q hQ z) x i=
        BallPoincare.coordinateGradient Q x i*graphValue z x*MatrixFiber.transpose (Q x)+
        Q x*graphGradient z x i*MatrixFiber.transpose (Q x)+
        Q x*graphValue z x*MatrixFiber.transpose (BallPoincare.coordinateGradient Q x i) := by
  let zl := SmoothMatrixH1GraphTransport.left c hr Q hQ z
  let zr := SmoothMatrixH1GraphTransport.right c hr (fun x=>MatrixFiber.transpose (Q x))
    (MatrixFiber.transposeL.contDiff.comp hQ) zl
  filter_upwards [gradient_congr_ae c (SmoothMatrixH1GraphTransport.conjugate c hr Q hQ z) zr
      (conjugate_apply c hr Q hQ z),
    right_gradient_ae c hr (fun x=>MatrixFiber.transpose (Q x))
      (MatrixFiber.transposeL.contDiff.comp hQ) zl,
    left_gradient_ae c hr Q hQ z,SmoothMatrixH1GraphTransport.left_value_ae c hr Q hQ z]
    with x he ho hi hv
  intro i
  have hmid : graphGradient zr x i=
      (BallPoincare.coordinateGradient Q x i*graphValue z x+Q x*graphGradient z x i)*MatrixFiber.transpose (Q x)+
        (Q x*graphValue z x)*MatrixFiber.transpose (BallPoincare.coordinateGradient Q x i) :=
    (ho i).trans (congrArg₂ (·+·)
      (congrArg (fun D : MatrixFiber rank=>D*MatrixFiber.transpose (Q x)) (hi i))
      (congrArg₂ (·*·) hv (transpose_coordinate_gradient Q hQ x i)))
  exact (he i).trans (hmid.trans (conjugate_algebra _ _ _ _))

end
end YangMillsUniqueness.Spatial.SmoothMatrixH1GraphDerivative
