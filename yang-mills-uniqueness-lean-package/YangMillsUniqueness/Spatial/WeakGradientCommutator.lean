import YangMillsUniqueness.Spatial.WeakMatrixProduct
import YangMillsUniqueness.Spatial.WeakCoulombSubtraction

/-! Actual L1 weak derivatives of H1 matrix commutators, derived from
the proved product rule. No boundedness or second derivatives of the
potentials are required. -/
namespace YangMillsUniqueness.Spatial.WeakGradientCommutator
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {b : Domain} {r : ℝ}
local notation "μ" => domainMeasure (ball b r)

def value (q v : Lp (MatrixFiber rank) 2 μ) : Lp (MatrixFiber rank) 1 μ :=
  WeakMatrixProduct.valueProduct q v-WeakMatrixProduct.valueProduct v q

def gradient (q : Lp (MatrixFiber rank) 2 μ) (D : Lp (CoefficientFiber rank) 2 μ)
    (v : Lp (MatrixFiber rank) 2 μ) (E : Lp (CoefficientFiber rank) 2 μ) : Lp (CoefficientFiber rank) 1 μ :=
  WeakMatrixProduct.gradientProduct q D v E-WeakMatrixProduct.gradientProduct v E q D

theorem value_ae (q v : Lp (MatrixFiber rank) 2 μ) : value q v =ᵐ[μ] fun x => ⁅q x,v x⁆ := by
  filter_upwards [Lp.coeFn_sub (WeakMatrixProduct.valueProduct q v) (WeakMatrixProduct.valueProduct v q),
    WeakMatrixProduct.valueProduct_ae q v,WeakMatrixProduct.valueProduct_ae v q] with x he hq hv
  exact he.trans (congrArg₂ (fun a b : MatrixFiber rank => a-b) hq hv)

theorem gradient_ae (q : Lp (MatrixFiber rank) 2 μ) (D : Lp (CoefficientFiber rank) 2 μ)
    (v : Lp (MatrixFiber rank) 2 μ) (E : Lp (CoefficientFiber rank) 2 μ) :
    gradient q D v E =ᵐ[μ] fun x => WithLp.toLp 2 (fun i : Fin 4 => ⁅D x i,v x⁆+⁅q x,E x i⁆) := by
  filter_upwards [Lp.coeFn_sub (WeakMatrixProduct.gradientProduct q D v E) (WeakMatrixProduct.gradientProduct v E q D),
    WeakMatrixProduct.gradientProduct_ae q D v E,WeakMatrixProduct.gradientProduct_ae v E q D] with x he hq hv
  refine he.trans ?_
  apply PiLp.ext
  intro i
  simp only [Pi.sub_apply,PiLp.sub_apply,PiLp.toLp_apply]
  rw [hq i,hv i]
  simp only [Ring.lie_def]
  noncomm_ring

theorem weak (hr : 0<r) (q : Lp (MatrixFiber rank) 2 μ) (D : Lp (CoefficientFiber rank) 2 μ)
    (v : Lp (MatrixFiber rank) 2 μ) (E : Lp (CoefficientFiber rank) 2 μ)
    (hq : WeakGradient (ball b r) q D) (hv : WeakGradient (ball b r) v E) :
    WeakGradient (ball b r) (value q v) (gradient q D v E) :=
  SmoothWeakGradient.weakGradient_congr
    (WeakCoulombSubtraction.weakGradient_sub (WeakMatrixProduct.weakGradient_product hr q D hq v E hv)
      (WeakMatrixProduct.weakGradient_product hr v E hv q D hq))
    (Lp.coeFn_sub _ _).symm (Lp.coeFn_sub _ _).symm

theorem weak_pointwise (hr : 0<r) (q : Lp (MatrixFiber rank) 2 μ) (D : Lp (CoefficientFiber rank) 2 μ)
    (v : Lp (MatrixFiber rank) 2 μ) (E : Lp (CoefficientFiber rank) 2 μ)
    (hq : WeakGradient (ball b r) q D) (hv : WeakGradient (ball b r) v E) :
    WeakGradient (ball b r) (fun x => ⁅q x,v x⁆)
      (fun x => WithLp.toLp 2 (fun i : Fin 4 => ⁅D x i,v x⁆+⁅q x,E x i⁆)) :=
  SmoothWeakGradient.weakGradient_congr (weak hr q D v E hq hv) (value_ae q v) (gradient_ae q D v E)

end
end YangMillsUniqueness.Spatial.WeakGradientCommutator
