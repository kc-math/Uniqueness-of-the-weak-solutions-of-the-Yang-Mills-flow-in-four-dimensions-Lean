import YangMillsUniqueness.Gauge.TensorCurvatureTransfer
import YangMillsUniqueness.Geometry.MatrixAlgebra

/-!
# Fixed orthogonal conjugation as actual bounded L2 operators

Both the connection array and the full curvature tensor are conjugated
by the same measurable orthogonal gauge. The resulting operators are
real linear isometries, so strong L2 limits pass through them directly.
-/

namespace YangMillsUniqueness.Gauge.FixedOrthogonalConjugation

noncomputable section
open MeasureTheory Geometry Spatial Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {rank : ℕ}

private theorem action_add (S : MatrixFiber rank) (a b : CoefficientFiber rank) :
    GaugeForcing.action S S (a+b) = GaugeForcing.action S S a + GaugeForcing.action S S b := by
  ext i
  simp only [GaugeForcing.action_apply, PiLp.add_apply, mul_add, add_mul]

private theorem action_smul (S : MatrixFiber rank) (s : ℝ) (a : CoefficientFiber rank) :
    GaugeForcing.action S S (s • a) = s • GaugeForcing.action S S a := by
  ext i
  simp only [GaugeForcing.action_apply, PiLp.smul_apply, mul_smul_comm, smul_mul_assoc]

variable (S : Lp (MatrixFiber rank) 2 μ)
    (hS : ∀ᵐ x ∂μ, S x * MatrixFiber.transpose (S x) = 1)

def coefficient (a : Lp (CoefficientFiber rank) 2 μ) : Lp (CoefficientFiber rank) 2 μ :=
  GaugeForcing.toLp (Lp.aestronglyMeasurable S) (Lp.aestronglyMeasurable S) hS hS a

theorem coefficient_ae (a : Lp (CoefficientFiber rank) 2 μ) :
    coefficient S hS a =ᵐ[μ] fun x => GaugeForcing.action (S x) (S x) (a x) :=
  GaugeForcing.toLp_ae _ _ _ _ _

theorem norm_coefficient (a : Lp (CoefficientFiber rank) 2 μ) : ‖coefficient S hS a‖ = ‖a‖ :=
  GaugeForcing.norm_toLp _ _ _ _ _

private def coefficientLinear : Lp (CoefficientFiber rank) 2 μ →ₗ[ℝ] Lp (CoefficientFiber rank) 2 μ where
  toFun := coefficient S hS
  map_add' a b := by
    apply Lp.ext
    filter_upwards [coefficient_ae S hS (a+b), coefficient_ae S hS a, coefficient_ae S hS b,
      Lp.coeFn_add a b, Lp.coeFn_add (coefficient S hS a) (coefficient S hS b)] with x hc ha hb hi ho
    change coefficient S hS (a+b) x = (coefficient S hS a + coefficient S hS b : Lp (CoefficientFiber rank) 2 μ) x
    rw [hc, ho]
    change GaugeForcing.action (S x) (S x) ((a+b : Lp (CoefficientFiber rank) 2 μ) x) =
      coefficient S hS a x + coefficient S hS b x
    rw [hi, ha, hb]
    exact action_add (S x) (a x) (b x)
  map_smul' s a := by
    apply Lp.ext
    filter_upwards [coefficient_ae S hS (s • a), coefficient_ae S hS a,
      Lp.coeFn_smul s a, Lp.coeFn_smul s (coefficient S hS a)] with x hc ha hi ho
    change coefficient S hS (s • a) x = (s • coefficient S hS a : Lp (CoefficientFiber rank) 2 μ) x
    rw [hc, ho]
    change GaugeForcing.action (S x) (S x) ((s • a : Lp (CoefficientFiber rank) 2 μ) x) =
      s • coefficient S hS a x
    rw [hi, ha]
    exact action_smul (S x) s (a x)

def coefficientL : Lp (CoefficientFiber rank) 2 μ →L[ℝ] Lp (CoefficientFiber rank) 2 μ :=
  (coefficientLinear S hS).mkContinuous 1 (fun a => by
    change ‖coefficient S hS a‖ ≤ 1 * ‖a‖
    rw [norm_coefficient, one_mul])

@[simp] theorem coefficientL_apply (a : Lp (CoefficientFiber rank) 2 μ) :
    coefficientL S hS a = coefficient S hS a := rfl

private theorem tensorAction_add (Q : MatrixFiber rank) (F E : HilbertCurvature.TensorFiber rank) :
    TensorCurvatureTransfer.action Q (F+E) = TensorCurvatureTransfer.action Q F + TensorCurvatureTransfer.action Q E := by
  ext i j
  simp only [TensorCurvatureTransfer.action_apply, PiLp.add_apply, mul_add, add_mul]

private theorem tensorAction_smul (Q : MatrixFiber rank) (s : ℝ) (F : HilbertCurvature.TensorFiber rank) :
    TensorCurvatureTransfer.action Q (s • F) = s • TensorCurvatureTransfer.action Q F := by
  ext i j
  simp only [TensorCurvatureTransfer.action_apply, PiLp.smul_apply, mul_smul_comm, smul_mul_assoc]

private def tensorLinear : Lp (HilbertCurvature.TensorFiber rank) 2 μ →ₗ[ℝ]
    Lp (HilbertCurvature.TensorFiber rank) 2 μ where
  toFun := fun F => TensorCurvatureTransfer.conjugate S F hS
  map_add' F E := by
    apply Lp.ext
    filter_upwards [TensorCurvatureTransfer.conjugate_ae S (F+E) hS,
      TensorCurvatureTransfer.conjugate_ae S F hS, TensorCurvatureTransfer.conjugate_ae S E hS,
      Lp.coeFn_add F E,
      Lp.coeFn_add (TensorCurvatureTransfer.conjugate S F hS) (TensorCurvatureTransfer.conjugate S E hS)]
      with x hc hf he hi ho
    change TensorCurvatureTransfer.conjugate S (F+E) hS x =
      (TensorCurvatureTransfer.conjugate S F hS + TensorCurvatureTransfer.conjugate S E hS :
        Lp (HilbertCurvature.TensorFiber rank) 2 μ) x
    rw [hc, ho]
    change TensorCurvatureTransfer.action (S x) ((F+E : Lp (HilbertCurvature.TensorFiber rank) 2 μ) x) =
      TensorCurvatureTransfer.conjugate S F hS x + TensorCurvatureTransfer.conjugate S E hS x
    rw [hi, hf, he]
    exact tensorAction_add (S x) (F x) (E x)
  map_smul' s F := by
    apply Lp.ext
    filter_upwards [TensorCurvatureTransfer.conjugate_ae S (s • F) hS,
      TensorCurvatureTransfer.conjugate_ae S F hS, Lp.coeFn_smul s F,
      Lp.coeFn_smul s (TensorCurvatureTransfer.conjugate S F hS)] with x hc hf hi ho
    change TensorCurvatureTransfer.conjugate S (s • F) hS x =
      (s • TensorCurvatureTransfer.conjugate S F hS : Lp (HilbertCurvature.TensorFiber rank) 2 μ) x
    rw [hc, ho]
    change TensorCurvatureTransfer.action (S x) ((s • F : Lp (HilbertCurvature.TensorFiber rank) 2 μ) x) =
      s • TensorCurvatureTransfer.conjugate S F hS x
    rw [hi, hf]
    exact tensorAction_smul (S x) s (F x)

def tensorL : Lp (HilbertCurvature.TensorFiber rank) 2 μ →L[ℝ] Lp (HilbertCurvature.TensorFiber rank) 2 μ :=
  (tensorLinear S hS).mkContinuous 1 (fun F => by
    change ‖TensorCurvatureTransfer.conjugate S F hS‖ ≤ 1 * ‖F‖
    rw [TensorCurvatureTransfer.norm_conjugate, one_mul])

@[simp] theorem tensorL_apply (F : Lp (HilbertCurvature.TensorFiber rank) 2 μ) :
    tensorL S hS F = TensorCurvatureTransfer.conjugate S F hS := rfl

end
end YangMillsUniqueness.Gauge.FixedOrthogonalConjugation
