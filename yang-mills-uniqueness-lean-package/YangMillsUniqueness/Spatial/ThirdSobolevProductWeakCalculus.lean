import YangMillsUniqueness.Spatial.ThirdSobolevGraph
import YangMillsUniqueness.Spatial.WeakMatrixProduct

/-!
# Genuine product calculus for the W2,3 graph

The existing L1 product rule for actual H1 pairs is transported to their
literal representatives. It applies both to the values and to each first
derivative of a W2,3 field. This uses genuine weak derivatives and finite
volume lowering, with no smooth W2,3 approximation premise.
-/

namespace YangMillsUniqueness.Spatial.ThirdSobolevProductWeakCalculus
noncomputable section
open MeasureTheory Geometry Set Metric Filter WithLp
open WeakCoulombAlignment ThirdSobolevGraph
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {c : Domain} {r : ℝ}

def rawGradient (q v : Domain → MatrixFiber rank) (D E : Domain → CoefficientFiber rank)
    (x : Domain) : CoefficientFiber rank := toLp 2 (fun i => D x i * v x + q x * E x i)

theorem weakGradient_mul (hr : 0 < r)
    (q v : Domain → MatrixFiber rank) (D E : Domain → CoefficientFiber rank)
    (hq : MemLp q 2 (domainMeasure (ball c r))) (hD : MemLp D 2 (domainMeasure (ball c r)))
    (hv : MemLp v 2 (domainMeasure (ball c r))) (hE : MemLp E 2 (domainMeasure (ball c r)))
    (hwq : WeakGradient (ball c r) q D) (hwv : WeakGradient (ball c r) v E) :
    WeakGradient (ball c r) (fun x => q x * v x) (rawGradient q v D E) := by
  let q2 := hq.toLp q
  let D2 := hD.toLp D
  let v2 := hv.toLp v
  let E2 := hE.toLp E
  have hq2 : q2 =ᵐ[domainMeasure (ball c r)] q := hq.coeFn_toLp
  have hD2 : D2 =ᵐ[domainMeasure (ball c r)] D := hD.coeFn_toLp
  have hv2 : v2 =ᵐ[domainMeasure (ball c r)] v := hv.coeFn_toLp
  have hE2 : E2 =ᵐ[domainMeasure (ball c r)] E := hE.coeFn_toLp
  have hqw : WeakGradient (ball c r) q2 D2 :=
    SmoothWeakGradient.weakGradient_congr hwq hq2.symm hD2.symm
  have hvw : WeakGradient (ball c r) v2 E2 :=
    SmoothWeakGradient.weakGradient_congr hwv hv2.symm hE2.symm
  apply SmoothWeakGradient.weakGradient_congr
    (WeakMatrixProduct.weakGradient_product hr q2 D2 hqw v2 E2 hvw)
  · filter_upwards [WeakMatrixProduct.valueProduct_ae q2 v2,hq2,hv2] with x hp hqx hvx
    exact hp.trans (congrArg₂ (· * ·) hqx hvx)
  · filter_upwards [WeakMatrixProduct.gradientProduct_ae q2 D2 v2 E2,hq2,hD2,hv2,hE2]
      with x hp hqx hDx hvx hEx
    apply PiLp.ext
    intro i
    change WeakMatrixProduct.gradientProduct q2 D2 v2 E2 x i = _
    rw [hp i,hqx,hDx,hvx,hEx]
    rfl

theorem weakGradient_add {U : Set Domain}
    {q v : Domain → MatrixFiber rank} {D E : Domain → CoefficientFiber rank}
    (hq : WeakGradient U q D) (hv : WeakGradient U v E) :
    WeakGradient U (fun x => q x+v x) (fun x => D x+E x) := by
  intro φ hφ hs hu i
  obtain ⟨hi,hj,he⟩ := hq φ hφ hs hu i
  obtain ⟨hk,hl,hf⟩ := hv φ hφ hs hu i
  refine ⟨by simpa only [smul_add, Pi.add_def] using hi.add hk,
    by simpa only [PiLp.add_apply,smul_add, Pi.add_def] using hj.add hl, ?_⟩
  simp only [PiLp.add_apply,smul_add]
  rw [integral_add hi hk,integral_add hj hl,he,hf]
  abel

theorem memLp_value_two (z : Space (rank := rank) (ball c r)) :
    MemLp (value (ball c r) z) 2 (domainMeasure (ball c r)) :=
  (Lp.memLp _).mono_exponent (by norm_num)

theorem memLp_gradient_two (z : Space (rank := rank) (ball c r)) :
    MemLp (gradient (ball c r) z) 2 (domainMeasure (ball c r)) :=
  (Lp.memLp _).mono_exponent (by norm_num)

theorem memLp_component_two (z : Space (rank := rank) (ball c r)) (i : Fin 4) :
    MemLp (fun x => gradient (ball c r) z x i) 2 (domainMeasure (ball c r)) :=
  ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).comp_memLp'
    (Lp.memLp (gradient (ball c r) z))).mono_exponent (by norm_num)

theorem memLp_row_two (z : Space (rank := rank) (ball c r)) (i : Fin 4) :
    MemLp (fun x => hessian (ball c r) z x i) 2 (domainMeasure (ball c r)) :=
  ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i).comp_memLp'
    (Lp.memLp (hessian (ball c r) z))).mono_exponent (by norm_num)

theorem weak_hessian_raw (z : Space (rank := rank) (ball c r)) (i : Fin 4) :
    WeakGradient (ball c r) (fun x => gradient (ball c r) z x i)
      (fun x => hessian (ball c r) z x i) :=
  SmoothWeakGradient.weakGradient_congr (weak_hessian (ball c r) z i)
    (EventuallyEq.refl _ _) (row_ae (ball c r) i (hessian (ball c r) z))

theorem weak_product (hr : 0 < r) (z w : Space (rank := rank) (ball c r)) :
    WeakGradient (ball c r)
      (fun x => value (ball c r) z x * value (ball c r) w x)
      (rawGradient (value (ball c r) z) (value (ball c r) w)
        (gradient (ball c r) z) (gradient (ball c r) w)) :=
  weakGradient_mul hr _ _ _ _ (memLp_value_two z) (memLp_gradient_two z)
    (memLp_value_two w) (memLp_gradient_two w) (weak_gradient _ z) (weak_gradient _ w)

def rawHessianRow (z w : Space (rank := rank) (ball c r)) (i : Fin 4) (x : Domain) :
    CoefficientFiber rank := toLp 2 (fun j =>
  hessian (ball c r) z x i j * value (ball c r) w x +
    gradient (ball c r) z x i * gradient (ball c r) w x j +
    gradient (ball c r) z x j * gradient (ball c r) w x i +
    value (ball c r) z x * hessian (ball c r) w x i j)

theorem weak_product_derivative (hr : 0 < r) (z w : Space (rank := rank) (ball c r)) (i : Fin 4) :
    WeakGradient (ball c r)
      (fun x => gradient (ball c r) z x i * value (ball c r) w x +
        value (ball c r) z x * gradient (ball c r) w x i)
      (rawHessianRow z w i) := by
  have hleft := weakGradient_mul hr
    (fun x => gradient (ball c r) z x i) (value (ball c r) w)
    (fun x => hessian (ball c r) z x i) (gradient (ball c r) w)
    (memLp_component_two z i) (memLp_row_two z i) (memLp_value_two w) (memLp_gradient_two w)
    (weak_hessian_raw z i) (weak_gradient _ w)
  have hright := weakGradient_mul hr
    (value (ball c r) z) (fun x => gradient (ball c r) w x i)
    (gradient (ball c r) z) (fun x => hessian (ball c r) w x i)
    (memLp_value_two z) (memLp_gradient_two z) (memLp_component_two w i) (memLp_row_two w i)
    (weak_gradient _ z) (weak_hessian_raw w i)
  apply SmoothWeakGradient.weakGradient_congr (weakGradient_add hleft hright)
    (EventuallyEq.refl _ _)
  exact Eventually.of_forall fun x => PiLp.ext fun j => by
    simp only [rawGradient,rawHessianRow,PiLp.add_apply,PiLp.toLp_apply]
    abel

theorem weak_product_of_ae (hr : 0 < r) (z w : Space (rank := rank) (ball c r))
    (q : Value (rank := rank) (ball c r)) (D : Gradient (rank := rank) (ball c r))
    (hq : q =ᵐ[domainMeasure (ball c r)] fun x => value (ball c r) z x * value (ball c r) w x)
    (hD : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i : Fin 4,
      D x i = gradient (ball c r) z x i * value (ball c r) w x +
        value (ball c r) z x * gradient (ball c r) w x i) :
    WeakGradient (ball c r) q D := by
  apply SmoothWeakGradient.weakGradient_congr (weak_product hr z w) hq.symm
  filter_upwards [hD] with x hx
  exact PiLp.ext fun i => (hx i).symm

theorem weak_hessian_product_of_ae (hr : 0 < r) (z w : Space (rank := rank) (ball c r))
    (D : Gradient (rank := rank) (ball c r)) (H : Hessian (rank := rank) (ball c r))
    (hD : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i : Fin 4,
      D x i = gradient (ball c r) z x i * value (ball c r) w x +
        value (ball c r) z x * gradient (ball c r) w x i)
    (hH : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i j : Fin 4,
      H x i j = hessian (ball c r) z x i j * value (ball c r) w x +
        gradient (ball c r) z x i * gradient (ball c r) w x j +
        gradient (ball c r) z x j * gradient (ball c r) w x i +
        value (ball c r) z x * hessian (ball c r) w x i j) (i : Fin 4) :
    WeakGradient (ball c r) (fun x => D x i) (row (ball c r) i H) := by
  apply SmoothWeakGradient.weakGradient_congr (weak_product_derivative hr z w i)
  · exact hD.mono fun x hx => (hx i).symm
  · filter_upwards [hH,row_ae (ball c r) i H] with x hx hrow
    rw [hrow]
    exact PiLp.ext fun j => (hx i j).symm

def productOfAE (hr : 0 < r) (z w : Space (rank := rank) (ball c r))
    (q : Value (rank := rank) (ball c r)) (D : Gradient (rank := rank) (ball c r))
    (H : Hessian (rank := rank) (ball c r))
    (hq : q =ᵐ[domainMeasure (ball c r)] fun x => value (ball c r) z x * value (ball c r) w x)
    (hD : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i : Fin 4,
      D x i = gradient (ball c r) z x i * value (ball c r) w x +
        value (ball c r) z x * gradient (ball c r) w x i)
    (hH : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i j : Fin 4,
      H x i j = hessian (ball c r) z x i j * value (ball c r) w x +
        gradient (ball c r) z x i * gradient (ball c r) w x j +
        gradient (ball c r) z x j * gradient (ball c r) w x i +
        value (ball c r) z x * hessian (ball c r) w x i j) : Space (rank := rank) (ball c r) :=
  ofWeakHessian _ q D H (weak_product_of_ae hr z w q D hq hD)
    (weak_hessian_product_of_ae hr z w D H hD hH)

end
end YangMillsUniqueness.Spatial.ThirdSobolevProductWeakCalculus
