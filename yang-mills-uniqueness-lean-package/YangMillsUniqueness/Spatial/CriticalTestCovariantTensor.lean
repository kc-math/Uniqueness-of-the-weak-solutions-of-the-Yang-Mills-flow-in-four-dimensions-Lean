import YangMillsUniqueness.Spatial.BoundedTestCovariantTensor
import YangMillsUniqueness.Analysis.BilinearLimit

/-! The actual covariant exterior derivative of a critical L4 test at
an L4 connection, with genuine L2 spatial derivative. It is an L2 tensor,
continuous in the critical values and derivative, and agrees with the
bounded-test construction whenever the representatives agree. -/

namespace YangMillsUniqueness.Spatial.CriticalTestCovariantTensor
noncomputable section
open MeasureTheory Geometry Filter HilbertCurvature WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure X)

def perturbation (a ψ : Lp (CoefficientFiber rank) 4 μ) : Lp (TensorFiber rank) 2 μ :=
  -BoundedTestCovariantTensor.exteriorLp μ (HilbertCurvature.bracket μ a ψ)

theorem perturbation_ae (a ψ : Lp (CoefficientFiber rank) 4 μ) :
    ∀ᵐ x ∂μ, ∀ i j, perturbation μ a ψ x i j=⁅a x i,ψ x j⁆-⁅a x j,ψ x i⁆ := by
  filter_upwards [Lp.coeFn_neg (BoundedTestCovariantTensor.exteriorLp μ (HilbertCurvature.bracket μ a ψ)),
    BoundedTestCovariantTensor.exteriorLp_ae μ (HilbertCurvature.bracket μ a ψ),HilbertCurvature.bracket_ae μ a ψ]
      with x hn he hb
  intro i j
  change perturbation μ a ψ x=_ at hn
  rw [hn]
  change -(BoundedTestCovariantTensor.exteriorLp μ (HilbertCurvature.bracket μ a ψ) x i j)=_
  rw [he i j,hb]
  change -(⁅a x j,ψ x i⁆-⁅a x i,ψ x j⁆)=_
  abel

theorem norm_perturbation_le (a ψ : Lp (CoefficientFiber rank) 4 μ) :
    ‖perturbation μ a ψ‖≤4*‖a‖*‖ψ‖ := by
  rw [perturbation,norm_neg]
  exact (BoundedTestCovariantTensor.norm_exteriorLp_le μ _).trans
    ((mul_le_mul_of_nonneg_left (HilbertCurvature.norm_bracket_le μ a ψ) (by norm_num)).trans_eq (by ring))

def full (D : Lp (TensorFiber rank) 2 μ) (a ψ : Lp (CoefficientFiber rank) 4 μ) : Lp (TensorFiber rank) 2 μ :=
  BoundedTestCovariantTensor.exteriorLp μ D+perturbation μ a ψ

theorem full_ae (D : Lp (TensorFiber rank) 2 μ) (a ψ : Lp (CoefficientFiber rank) 4 μ) :
    ∀ᵐ x ∂μ, ∀ i j, full μ D a ψ x i j=D x j i-D x i j+⁅a x i,ψ x j⁆-⁅a x j,ψ x i⁆ := by
  filter_upwards [Lp.coeFn_add (BoundedTestCovariantTensor.exteriorLp μ D) (perturbation μ a ψ),
    BoundedTestCovariantTensor.exteriorLp_ae μ D,perturbation_ae μ a ψ] with x ha he hp
  intro i j
  change full μ D a ψ x=_ at ha
  rw [ha]
  change BoundedTestCovariantTensor.exteriorLp μ D x i j+perturbation μ a ψ x i j=_
  rw [he i j,hp i j]
  abel

theorem norm_full_le (D : Lp (TensorFiber rank) 2 μ) (a ψ : Lp (CoefficientFiber rank) 4 μ) :
    ‖full μ D a ψ‖≤2*‖D‖+4*‖a‖*‖ψ‖ :=
  (norm_add_le _ _).trans (add_le_add (BoundedTestCovariantTensor.norm_exteriorLp_le μ D) (norm_perturbation_le μ a ψ))

theorem tendsto_full {J : Type*} {l : Filter J}
    {D : J → Lp (TensorFiber rank) 2 μ} {D₀ : Lp (TensorFiber rank) 2 μ}
    {a ψ : J → Lp (CoefficientFiber rank) 4 μ} {a₀ ψ₀ : Lp (CoefficientFiber rank) 4 μ}
    (hD : Tendsto D l (𝓝 D₀)) (ha : Tendsto a l (𝓝 a₀)) (hψ : Tendsto ψ l (𝓝 ψ₀)) :
    Tendsto (fun n => full μ (D n) (a n) (ψ n)) l (𝓝 (full μ D₀ a₀ ψ₀)) :=
  (((BoundedTestCovariantTensor.exteriorLp μ).continuous.tendsto D₀).comp hD).add
    ((((BoundedTestCovariantTensor.exteriorLp μ).continuous.tendsto _).comp
      (BilinearLimit.tendsto (HilbertCurvature.bracket μ) ha hψ)).neg)

theorem eq_bounded (D : Lp (TensorFiber rank) 2 μ)
    (a : Lp (CoefficientFiber rank) 4 μ) (A : Lp (CoefficientFiber rank) 2 μ)
    (ψ : Lp (CoefficientFiber rank) 4 μ) (P : Lp (CoefficientFiber rank) ∞ μ)
    (ha : a =ᵐ[μ] A) (hψ : ψ =ᵐ[μ] P) :
    full μ D a ψ=BoundedTestCovariantTensor.full μ D A P := by
  apply Lp.ext
  filter_upwards [full_ae μ D a ψ,BoundedTestCovariantTensor.full_ae μ D A P,ha,hψ] with x hc hb hA hP
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  rw [hc i j,hb i j,hA,hP]

end
end YangMillsUniqueness.Spatial.CriticalTestCovariantTensor
