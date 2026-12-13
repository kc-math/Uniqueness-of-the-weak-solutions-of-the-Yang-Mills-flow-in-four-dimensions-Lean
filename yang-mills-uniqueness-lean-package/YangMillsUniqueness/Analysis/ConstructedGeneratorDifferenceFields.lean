import YangMillsUniqueness.Analysis.ConstructedTemporalEvolutionFields
import YangMillsUniqueness.Spatial.WeakCoulombSubtraction

/-! The difference generator and its actual weak gradient and critical
class come from the same two temporal outputs. Mean zero and the ball
Sobolev theorem give the critical estimate. Differentiated coordinate
Coulomb normalization gives exact Euclidean orthogonality of the
connection velocity and the generator gradient. -/

namespace YangMillsUniqueness.ConstructedGeneratorDifferenceFields
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment HilbertCurvature
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A B : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F H : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W Z : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (U : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (V : ConstructedCoulombTemporal.Output G b r T ρ hT B H S₀ Z)
local notation "μ" => domainMeasure (ball b r)
local notation "ν" => volume.restrict (Ioo (0 : ℝ) T)

def sigma (t : ℝ) : Lp (MatrixFiber rank) 2 μ := U.generator t-V.generator t
def gradient (t : ℝ) : Lp (CoefficientFiber rank) 2 μ := U.temporal.spatial t-V.temporal.spatial t
def critical (t : ℝ) : Lp (MatrixFiber rank) 4 μ := U.temporal.critical t-V.temporal.critical t
def velocity (t : ℝ) : Lp (CoefficientFiber rank) 2 μ := U.temporal.velocity t-V.temporal.velocity t
def residual (t : ℝ) : Lp (CoefficientFiber rank) 2 μ := velocity U V t-gradient U V t
def forcing (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  ConstructedTemporalEvolutionFields.forcing U t-ConstructedTemporalEvolutionFields.forcing V t
def connectionDifference (t : ℝ) : Lp (CoefficientFiber rank) 4 μ :=
  (U.node (projIcc 0 T hT.le t)).connection.four-(V.node (projIcc 0 T hT.le t)).connection.four
def curvatureDifference (t : ℝ) : Lp (TensorFiber rank) 2 μ :=
  (U.node (projIcc 0 T hT.le t)).connection.curvature-(V.node (projIcc 0 T hT.le t)).connection.curvature

theorem weak_gradient : ∀ᵐ t ∂ν, WeakGradient (ball b r) (sigma U V t) (gradient U V t) := by
  filter_upwards [ConstructedTemporalEvolutionFields.generator_weak_gradient U,
    ConstructedTemporalEvolutionFields.generator_weak_gradient V] with t hu hv
  exact WeakCoulombSubtraction.weakGradient_lp_sub _ _ _ _ hu hv

theorem compatible : ∀ᵐ t ∂ν, critical U V t =ᵐ[μ] sigma U V t := by
  filter_upwards [U.critical_generator_ae,V.critical_generator_ae] with t hu hv
  filter_upwards [Lp.coeFn_sub (U.temporal.critical t) (V.temporal.critical t),
    Lp.coeFn_sub (U.generator t) (V.generator t),hu,hv] with x hc hs hu hv
  exact hc.trans ((congrArg₂ (fun a b : MatrixFiber rank => a-b) hu hv).trans hs.symm)

theorem mean_zero : ∀ᵐ t ∂ν, (∫ x,sigma U V t x ∂μ)=0 := by
  filter_upwards [U.generator_mean_zero,V.generator_mean_zero] with t hu hv
  have hUi : Integrable (U.generator t) μ := MemLp.integrable (by norm_num) (Lp.memLp _)
  have hVi : Integrable (V.generator t) μ := MemLp.integrable (by norm_num) (Lp.memLp _)
  calc
    _ = ∫ x,(U.generator t x-V.generator t x) ∂μ := integral_congr_ae (Lp.coeFn_sub _ _)
    _ = 0 := by rw [integral_sub hUi hVi,hu,hv,sub_self]

theorem critical_bound (hr : 0<r) : ∀ᵐ t ∂ν,
    ‖critical U V t‖≤(17*(SmoothBallSobolev.smoothConstant : ℝ))*‖gradient U V t‖ := by
  filter_upwards [weak_gradient U V,mean_zero U V,compatible U V] with t hw hm hc
  obtain ⟨hq,hb⟩ := SmoothBallSobolev.strongCriticalBound_ball rank b hr (sigma U V t) (gradient U V t) hw hm
  have he : critical U V t=hq.toLp (sigma U V t) := Lp.ext (hc.trans hq.coeFn_toLp.symm)
  rw [he,Lp.norm_toLp]
  exact hb

theorem normal_velocity : ∀ᵐ t ∂ν, WeakNormalCoulomb (ball b r) (U.temporal.velocity t) := by
  have he := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self) U.temporal.velocity_ae
  filter_upwards [U.temporal.ae_normalCoulomb,he] with t hn he
  rw [he]
  exact hn

theorem velocity_normal : ∀ᵐ t ∂ν, WeakNormalCoulomb (ball b r) (velocity U V t) := by
  filter_upwards [normal_velocity U,normal_velocity V] with t hu hv
  exact WeakCoulombSubtraction.weakNormalCoulomb_congr
    (WeakCoulombSubtraction.weakNormalCoulomb_sub (Lp.memLp _) (Lp.memLp _) hu hv)
    (Lp.coeFn_sub (U.temporal.velocity t) (V.temporal.velocity t)).symm

theorem orthogonal : ∀ᵐ t ∂ν, inner ℝ (velocity U V t) (gradient U V t)=0 := by
  filter_upwards [velocity_normal U V,weak_gradient U V] with t hn hw
  exact CoulombTimeDerivative.inner_gradient_eq_zero (ball b r) _ hn _ _ hw

theorem pythagorean : ∀ᵐ t ∂ν,
    ‖velocity U V t‖^2+‖gradient U V t‖^2=‖residual U V t‖^2 := by
  filter_upwards [orthogonal U V] with t ht
  dsimp only [residual]
  rw [norm_sub_sq_real,ht]
  ring

theorem gradient_le_residual : ∀ᵐ t ∂ν, ‖gradient U V t‖≤‖residual U V t‖ := by
  filter_upwards [pythagorean U V] with t ht
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  nlinarith [sq_nonneg ‖velocity U V t‖]

theorem velocity_le_residual : ∀ᵐ t ∂ν, ‖velocity U V t‖≤‖residual U V t‖ := by
  filter_upwards [pythagorean U V] with t ht
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  nlinarith [sq_nonneg ‖gradient U V t‖]

end
end YangMillsUniqueness.ConstructedGeneratorDifferenceFields
