import YangMillsUniqueness.Spatial.OpenOneFormCurvature

/-! Actual L2 covariant exterior tensors for a rough L2 connection and
bounded test values. Antisymmetrization is a bounded linear map, and the
connection-dependent term is a bounded L2-to-L2 operator. No derivative of
the rough connection is needed. -/

namespace YangMillsUniqueness.Spatial.BoundedTestCovariantTensor
noncomputable section
open MeasureTheory Geometry Filter
open WeakCoulombAlignment HilbertCurvature
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
local instance : ENNReal.HolderTriple (2 : ℝ≥0∞) ∞ 2 := ⟨by simp⟩
variable {rank : ℕ}

private def transposeLinear : TensorFiber rank →ₗ[ℝ] TensorFiber rank where
  toFun D := WithLp.toLp 2 (fun a => WithLp.toLp 2 (fun b => D b a))
  map_add' D E := by ext a b; rfl
  map_smul' c D := by ext a b; rfl

private theorem transpose_norm (D : TensorFiber rank) : ‖transposeLinear D‖=‖D‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [transposeLinear,LinearMap.coe_mk,AddHom.coe_mk,PiLp.norm_sq_eq_of_L2,PiLp.toLp_apply]
  exact Finset.sum_comm

def transpose : TensorFiber rank →L[ℝ] TensorFiber rank :=
  transposeLinear.mkContinuous 1 (by intro D; simpa only [one_mul] using (transpose_norm D).le)

def exterior : TensorFiber rank →L[ℝ] TensorFiber rank := transpose-ContinuousLinearMap.id ℝ _

theorem exterior_apply (D : TensorFiber rank) (a b : Fin 4) : exterior D a b=D b a-D a b := rfl

theorem norm_exterior_le : ‖exterior (rank := rank)‖≤2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro D
  change ‖transpose D-D‖≤_
  exact (norm_sub_le _ _).trans (by rw [show ‖transpose D‖=‖D‖ from transpose_norm D]; linarith)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

def exteriorLp : Lp (TensorFiber rank) 2 μ →L[ℝ] Lp (TensorFiber rank) 2 μ := exterior.compLpL 2 μ

theorem exteriorLp_ae (D : Lp (TensorFiber rank) 2 μ) :
    ∀ᵐ x ∂μ, ∀ a b : Fin 4, exteriorLp μ D x a b=D x b a-D x a b := by
  filter_upwards [(exterior (rank := rank)).coeFn_compLpL D] with x hx
  intro a b
  exact congrArg (fun V : TensorFiber rank => V a b) hx

theorem norm_exteriorLp_le (D : Lp (TensorFiber rank) 2 μ) : ‖exteriorLp μ D‖≤2*‖D‖ :=
  ((exterior (rank := rank)).norm_compLp_le D).trans
    (mul_le_mul_of_nonneg_right norm_exterior_le (norm_nonneg D))

def cross : Lp (CoefficientFiber rank) 2 μ →L[ℝ]
    Lp (CoefficientFiber rank) ∞ μ →L[ℝ] Lp (TensorFiber rank) 2 μ :=
  HilbertCurvature.bracketBilin.holderL μ 2 ∞ 2

theorem cross_ae (a : Lp (CoefficientFiber rank) 2 μ) (ψ : Lp (CoefficientFiber rank) ∞ μ) :
    cross μ a ψ =ᵐ[μ] fun x => HilbertCurvature.bracketFiber (a x) (ψ x) :=
  (HilbertCurvature.bracketBilin (rank := rank)).coeFn_holder (r := 2) a ψ

theorem norm_cross_le (a : Lp (CoefficientFiber rank) 2 μ) (ψ : Lp (CoefficientFiber rank) ∞ μ) :
    ‖cross μ a ψ‖≤2*‖a‖*‖ψ‖ :=
  ((HilbertCurvature.bracketBilin (rank := rank)).norm_holder_apply_apply_le a ψ).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right HilbertCurvature.norm_bracketBilin_le
      (norm_nonneg a)) (norm_nonneg ψ))

def perturbation (ψ : Lp (CoefficientFiber rank) ∞ μ) :
    Lp (CoefficientFiber rank) 2 μ →L[ℝ] Lp (TensorFiber rank) 2 μ :=
  -(exteriorLp μ).comp ((cross μ).flip ψ)

theorem perturbation_ae (a : Lp (CoefficientFiber rank) 2 μ) (ψ : Lp (CoefficientFiber rank) ∞ μ) :
    ∀ᵐ x ∂μ, ∀ i j : Fin 4, perturbation μ ψ a x i j=⁅a x i,ψ x j⁆-⁅a x j,ψ x i⁆ := by
  filter_upwards [Lp.coeFn_neg (exteriorLp μ (cross μ a ψ)),exteriorLp_ae μ (cross μ a ψ),cross_ae μ a ψ]
    with x hn he hc
  intro i j
  change perturbation μ ψ a x=_ at hn
  rw [hn]
  change -(exteriorLp μ (cross μ a ψ) x i j)=_
  rw [he i j,hc]
  change -(⁅a x j,ψ x i⁆-⁅a x i,ψ x j⁆)=_
  abel

theorem norm_perturbation_le (a : Lp (CoefficientFiber rank) 2 μ) (ψ : Lp (CoefficientFiber rank) ∞ μ) :
    ‖perturbation μ ψ a‖≤4*‖ψ‖*‖a‖ := by
  have hn : ‖perturbation μ ψ a‖=‖exteriorLp μ (cross μ a ψ)‖ := norm_neg _
  rw [hn]
  calc
    _ ≤ 2*‖cross μ a ψ‖ := norm_exteriorLp_le μ _
    _ ≤ 2*(2*‖a‖*‖ψ‖) := mul_le_mul_of_nonneg_left (norm_cross_le μ a ψ) (by norm_num)
    _ = _ := by ring

def full (D : Lp (TensorFiber rank) 2 μ) (a : Lp (CoefficientFiber rank) 2 μ)
    (ψ : Lp (CoefficientFiber rank) ∞ μ) : Lp (TensorFiber rank) 2 μ := exteriorLp μ D+perturbation μ ψ a

theorem full_ae (D : Lp (TensorFiber rank) 2 μ) (a : Lp (CoefficientFiber rank) 2 μ)
    (ψ : Lp (CoefficientFiber rank) ∞ μ) :
    ∀ᵐ x ∂μ, ∀ i j : Fin 4,
      full μ D a ψ x i j=D x j i-D x i j+⁅a x i,ψ x j⁆-⁅a x j,ψ x i⁆ := by
  filter_upwards [Lp.coeFn_add (exteriorLp μ D) (perturbation μ ψ a),exteriorLp_ae μ D,perturbation_ae μ a ψ]
    with x hs he hp
  intro i j
  change full μ D a ψ x=_ at hs
  rw [hs]
  change exteriorLp μ D x i j+perturbation μ ψ a x i j=_
  rw [he i j,hp i j]
  abel

theorem norm_full_le (D : Lp (TensorFiber rank) 2 μ) (a : Lp (CoefficientFiber rank) 2 μ)
    (ψ : Lp (CoefficientFiber rank) ∞ μ) : ‖full μ D a ψ‖≤2*‖D‖+4*‖ψ‖*‖a‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_exteriorLp_le μ D) (norm_perturbation_le μ a ψ))

end
end YangMillsUniqueness.Spatial.BoundedTestCovariantTensor
