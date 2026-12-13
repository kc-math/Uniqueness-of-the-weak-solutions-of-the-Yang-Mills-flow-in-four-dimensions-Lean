import YangMillsUniqueness.Analysis.BoundedAlgebraImage
import YangMillsUniqueness.Spatial.ThirdSobolevExt
import YangMillsUniqueness.Spatial.ThirdSobolevProductWeak

/-!
# Actual W2,3 matrix fields as a complete Banach algebra

The bounded product has the genuine first and second weak derivatives.
Value uniqueness proves associativity and the constant identity is a
two-sided unit. The closed left-multiplication representation supplies an
equivalent Banach algebra and an analytic exponential on the original
W2,3 space. Its pointwise matrix identification is proved separately.
-/

namespace YangMillsUniqueness.Spatial.ThirdSobolevAlgebra
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

abbrev Space (rank : ℕ) (c : Domain) (r : ℝ) := ThirdSobolevGraph.Space (rank := rank) (ball c r)

def unit : Space rank c r := ThirdSobolevExt.constant (ball c r) 1

theorem unit_ae : value (ball c r) (unit (rank := rank) c (r := r)) =ᵐ[domainMeasure (ball c r)] fun _ => 1 :=
  ThirdSobolevExt.constant_ae _ _

theorem product_assoc (u v w : Space rank c r) :
    ThirdSobolevProductWeak.product c hr (ThirdSobolevProductWeak.product c hr u v) w =
      ThirdSobolevProductWeak.product c hr u (ThirdSobolevProductWeak.product c hr v w) := by
  apply ThirdSobolevExt.value_injective _ isOpen_ball
  apply Lp.ext
  filter_upwards [ThirdSobolevProductWeak.product_value_ae c hr
      (ThirdSobolevProductWeak.product c hr u v) w,
    ThirdSobolevProductWeak.product_value_ae c hr u (ThirdSobolevProductWeak.product c hr v w),
    ThirdSobolevProductWeak.product_value_ae c hr u v,
    ThirdSobolevProductWeak.product_value_ae c hr v w] with x hl hR huv hvw
  rw [hl,hR,huv,hvw,mul_assoc]

theorem unit_product (u : Space rank c r) : ThirdSobolevProductWeak.product c hr (unit c) u = u := by
  apply ThirdSobolevExt.value_injective _ isOpen_ball
  apply Lp.ext
  filter_upwards [ThirdSobolevProductWeak.product_value_ae c hr (unit c) u,unit_ae (rank := rank) c (r := r)]
    with x hp hu
  rw [hp,hu,one_mul]

theorem product_unit (u : Space rank c r) : ThirdSobolevProductWeak.product c hr u (unit c) = u := by
  apply ThirdSobolevExt.value_injective _ isOpen_ball
  apply Lp.ext
  filter_upwards [ThirdSobolevProductWeak.product_value_ae c hr u (unit c),unit_ae (rank := rank) c (r := r)]
    with x hp hu
  rw [hp,hu,mul_one]

def data : BoundedAlgebraImage.Product (Space rank c r) where
  mul := ThirdSobolevProductWeak.productL c hr
  unit := unit c
  assoc := product_assoc c hr
  left_unit := unit_product c hr
  right_unit := product_unit c hr

def algebra := BoundedAlgebraImage.algebra (data (rank := rank) c hr)
def equiv := BoundedAlgebraImage.equiv (data (rank := rank) c hr)

def exponential (u : Space rank c r) : Space rank c r := BoundedAlgebraImage.exponential (data c hr) u

theorem exponential_analytic (u : Space rank c r) : AnalyticAt ℝ (exponential c hr) u :=
  BoundedAlgebraImage.exponential_analytic (data c hr) u

theorem exponential_contDiff (n : WithTop ℕ∞) : ContDiff ℝ n (exponential (rank := rank) c hr) := by
  have ha : AnalyticOnNhd ℝ (exponential (rank := rank) c hr) Set.univ := fun u _ => exponential_analytic c hr u
  exact ha.contDiff

@[simp] theorem exponential_zero : exponential (rank := rank) c hr 0 = unit c :=
  BoundedAlgebraImage.exponential_zero (data c hr)

def power (u : Space rank c r) (n : ℕ) : Space rank c r := BoundedAlgebraImage.power (data c hr) u n

@[simp] theorem power_zero (u : Space rank c r) : power c hr u 0 = unit c := rfl
theorem power_succ (u : Space rank c r) (n : ℕ) :
    power c hr u (n+1) = ThirdSobolevProductWeak.product c hr (power c hr u n) u :=
  BoundedAlgebraImage.power_succ (data c hr) u n

theorem exponential_hasSum (u : Space rank c r) :
    HasSum (fun n : ℕ => (n.factorial⁻¹ : ℝ) • power c hr u n) (exponential c hr u) :=
  BoundedAlgebraImage.exponential_hasSum (data c hr) u

end
end YangMillsUniqueness.Spatial.ThirdSobolevAlgebra
