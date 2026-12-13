import YangMillsUniqueness.Spatial.ThirdSobolevProductDataHessian
import YangMillsUniqueness.Spatial.ThirdSobolevProductDataBounds
import YangMillsUniqueness.Spatial.ThirdSobolevProductWeakCalculus

/-!
# Bounded multiplication on the actual W2,3 graph

The constructed L3 product data satisfy the genuine weak first and second
derivative identities. Their proved joint norm bound gives multiplication
as a continuous bilinear map on the complete actual graph. No W2,3 smooth
density, product regularity, or target derivative formula is assumed.
-/

namespace YangMillsUniqueness.Spatial.ThirdSobolevProductWeak
noncomputable section
open MeasureTheory Geometry Set Metric Filter WithLp
open WeakCoulombAlignment ThirdSobolevGraph
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

abbrev BallSpace (rank : ℕ) (c : Domain) (r : ℝ) :=
  ThirdSobolevGraph.Space (rank := rank) (ball c r)

theorem weak_gradient_product (z w : BallSpace rank c r) :
    WeakGradient (ball c r) (ThirdSobolevProductData.valueProduct (rank := rank) (r := r) c hr z w)
      (ThirdSobolevProductData.gradientProduct (rank := rank) (r := r) c hr z w) :=
  ThirdSobolevProductWeakCalculus.weak_product_of_ae hr z w _ _
    (ThirdSobolevProductData.valueProduct_ae (rank := rank) (r := r) c hr z w)
    (ThirdSobolevProductData.gradientProduct_ae (rank := rank) (r := r) c hr z w)

theorem weak_hessian_product (z w : BallSpace rank c r) (i : Fin 4) :
    WeakGradient (ball c r)
      (fun x => ThirdSobolevProductData.gradientProduct (rank := rank) (r := r) c hr z w x i)
      (row (ball c r) i (ThirdSobolevProductData.hessianProduct (rank := rank) (r := r) c hr z w)) :=
  ThirdSobolevProductWeakCalculus.weak_hessian_product_of_ae hr z w _ _
    (ThirdSobolevProductData.gradientProduct_ae (rank := rank) (r := r) c hr z w)
    (ThirdSobolevProductData.hessianProduct_ae (rank := rank) (r := r) c hr z w) i

def product (z w : BallSpace rank c r) : BallSpace rank c r :=
  ofWeakHessian _ (ThirdSobolevProductData.valueProduct (rank := rank) (r := r) c hr z w)
    (ThirdSobolevProductData.gradientProduct (rank := rank) (r := r) c hr z w)
    (ThirdSobolevProductData.hessianProduct (rank := rank) (r := r) c hr z w)
    (weak_gradient_product (rank := rank) (r := r) c hr z w) (weak_hessian_product (rank := rank) (r := r) c hr z w)

@[simp] theorem product_value (z w : BallSpace rank c r) :
    value (ball c r) (product (rank := rank) (r := r) c hr z w) = ThirdSobolevProductData.valueProduct (rank := rank) (r := r) c hr z w := rfl
@[simp] theorem product_gradient (z w : BallSpace rank c r) :
    gradient (ball c r) (product (rank := rank) (r := r) c hr z w) = ThirdSobolevProductData.gradientProduct (rank := rank) (r := r) c hr z w := rfl
@[simp] theorem product_hessian (z w : BallSpace rank c r) :
    hessian (ball c r) (product (rank := rank) (r := r) c hr z w) = ThirdSobolevProductData.hessianProduct (rank := rank) (r := r) c hr z w := rfl

theorem product_value_ae (z w : BallSpace rank c r) :
    value (ball c r) (product (rank := rank) (r := r) c hr z w) =ᵐ[domainMeasure (ball c r)]
      fun x => value (ball c r) z x * value (ball c r) w x :=
  ThirdSobolevProductData.valueProduct_ae (rank := rank) (r := r) c hr z w

theorem product_add_left (z z' w : BallSpace rank c r) :
    product (rank := rank) (r := r) c hr (z+z') w = product (rank := rank) (r := r) c hr z w+product (rank := rank) (r := r) c hr z' w := by
  apply Subtype.ext
  apply Prod.ext
  · change ThirdSobolevProductData.valueProduct (rank := rank) (r := r) c hr (z+z') w =
      ThirdSobolevProductData.valueProduct (rank := rank) (r := r) c hr z w+ThirdSobolevProductData.valueProduct (rank := rank) (r := r) c hr z' w
    simp only [map_add,add_apply]
  · apply Prod.ext
    · change ThirdSobolevProductData.gradientProduct (rank := rank) (r := r) c hr (z+z') w =
        ThirdSobolevProductData.gradientProduct (rank := rank) (r := r) c hr z w+ThirdSobolevProductData.gradientProduct (rank := rank) (r := r) c hr z' w
      simp only [map_add,add_apply]
    · change ThirdSobolevProductData.hessianProduct (rank := rank) (r := r) c hr (z+z') w =
        ThirdSobolevProductData.hessianProduct (rank := rank) (r := r) c hr z w+ThirdSobolevProductData.hessianProduct (rank := rank) (r := r) c hr z' w
      simp only [map_add,add_apply]

theorem product_smul_left (s : ℝ) (z w : BallSpace rank c r) :
    product (rank := rank) (r := r) c hr (s • z) w = s • product (rank := rank) (r := r) c hr z w := by
  apply Subtype.ext
  apply Prod.ext
  · change ThirdSobolevProductData.valueProduct (rank := rank) (r := r) c hr (s • z) w = s • ThirdSobolevProductData.valueProduct (rank := rank) (r := r) c hr z w
    simp only [map_smul,smul_apply]
  · apply Prod.ext
    · change ThirdSobolevProductData.gradientProduct (rank := rank) (r := r) c hr (s • z) w = s • ThirdSobolevProductData.gradientProduct (rank := rank) (r := r) c hr z w
      simp only [map_smul,smul_apply]
    · change ThirdSobolevProductData.hessianProduct (rank := rank) (r := r) c hr (s • z) w = s • ThirdSobolevProductData.hessianProduct (rank := rank) (r := r) c hr z w
      simp only [map_smul,smul_apply]

theorem product_add_right (z w w' : BallSpace rank c r) :
    product (rank := rank) (r := r) c hr z (w+w') = product (rank := rank) (r := r) c hr z w+product (rank := rank) (r := r) c hr z w' := by
  apply Subtype.ext
  apply Prod.ext
  · change ThirdSobolevProductData.valueProduct (rank := rank) (r := r) c hr z (w+w') =
      ThirdSobolevProductData.valueProduct (rank := rank) (r := r) c hr z w+ThirdSobolevProductData.valueProduct (rank := rank) (r := r) c hr z w'
    exact map_add _ _ _
  · apply Prod.ext
    · change ThirdSobolevProductData.gradientProduct (rank := rank) (r := r) c hr z (w+w') =
        ThirdSobolevProductData.gradientProduct (rank := rank) (r := r) c hr z w+ThirdSobolevProductData.gradientProduct (rank := rank) (r := r) c hr z w'
      exact map_add _ _ _
    · change ThirdSobolevProductData.hessianProduct (rank := rank) (r := r) c hr z (w+w') =
        ThirdSobolevProductData.hessianProduct (rank := rank) (r := r) c hr z w+ThirdSobolevProductData.hessianProduct (rank := rank) (r := r) c hr z w'
      exact map_add _ _ _

theorem product_smul_right (s : ℝ) (z w : BallSpace rank c r) :
    product (rank := rank) (r := r) c hr z (s • w) = s • product (rank := rank) (r := r) c hr z w := by
  apply Subtype.ext
  apply Prod.ext
  · change ThirdSobolevProductData.valueProduct (rank := rank) (r := r) c hr z (s • w) = s • ThirdSobolevProductData.valueProduct (rank := rank) (r := r) c hr z w
    exact map_smul _ _ _
  · apply Prod.ext
    · change ThirdSobolevProductData.gradientProduct (rank := rank) (r := r) c hr z (s • w) = s • ThirdSobolevProductData.gradientProduct (rank := rank) (r := r) c hr z w
      exact map_smul _ _ _
    · change ThirdSobolevProductData.hessianProduct (rank := rank) (r := r) c hr z (s • w) = s • ThirdSobolevProductData.hessianProduct (rank := rank) (r := r) c hr z w
      exact map_smul _ _ _

def productLinear : BallSpace rank c r →ₗ[ℝ] BallSpace rank c r →ₗ[ℝ] BallSpace rank c r :=
  LinearMap.mk₂ ℝ (product (rank := rank) (r := r) c hr) (product_add_left (rank := rank) (r := r) c hr) (product_smul_left (rank := rank) (r := r) c hr)
    (product_add_right (rank := rank) (r := r) c hr) (product_smul_right (rank := rank) (r := r) c hr)

theorem norm_product_le (z w : BallSpace rank c r) :
    ‖product (rank := rank) (r := r) c hr z w‖ ≤ ThirdSobolevProductData.bound c r*‖z‖*‖w‖ := by
  change max ‖ThirdSobolevProductData.valueProduct (rank := rank) (r := r) c hr z w‖
    (max ‖ThirdSobolevProductData.gradientProduct (rank := rank) (r := r) c hr z w‖ ‖ThirdSobolevProductData.hessianProduct (rank := rank) (r := r) c hr z w‖) ≤ _
  exact max_le (ThirdSobolevProductData.norm_valueProduct_le (rank := rank) (r := r) c hr z w)
    (max_le (ThirdSobolevProductData.norm_gradientProduct_le (rank := rank) (r := r) c hr z w)
      (ThirdSobolevProductData.norm_hessianProduct_le (rank := rank) (r := r) c hr z w))

def productL : BallSpace rank c r →L[ℝ] BallSpace rank c r →L[ℝ] BallSpace rank c r :=
  (productLinear (rank := rank) (r := r) c hr).mkContinuous₂ (ThirdSobolevProductData.bound c r) (norm_product_le (rank := rank) (r := r) c hr)

@[simp] theorem productL_apply (z w : BallSpace rank c r) :
    productL (rank := rank) (r := r) c hr z w = product (rank := rank) (r := r) c hr z w := rfl

theorem norm_productL_le : ‖productL (rank := rank) c hr‖ ≤ ThirdSobolevProductData.bound c r :=
  (productLinear (rank := rank) (r := r) c hr).mkContinuous₂_norm_le (ThirdSobolevProductData.bound_nonneg c hr) (norm_product_le (rank := rank) (r := r) c hr)

end
end YangMillsUniqueness.Spatial.ThirdSobolevProductWeak
