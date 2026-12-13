import YangMillsUniqueness.Geometry.CollarSobolevWindow
import YangMillsUniqueness.Spatial.RescaledNeumannSmallness
import YangMillsUniqueness.Spatial.WeakCurvatureUniqueness

/-! Full nonlinear inverse-collar transport of genuine H1 one-forms.
The derivative contains the actual two-Jacobian principal term and the
actual derivative-of-Jacobian lower term. The critical L4 class and weak
curvature are transported by the same map. -/

namespace YangMillsUniqueness.Geometry.CollarOneFormSobolev
noncomputable section
open MeasureTheory Spatial Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace HilbertCurvature C2ChartCoefficients
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {B : MetricRadialTransverse.Coefficients}
  (d : SmallMetricBoundaryCollar.Data B) (r : ℝ) (hr : |r|<d.radius)
local notation "w" => CollarSobolevWindow.backward d r hr
local notation "hw" => CollarSobolevWindow.backward_image_subset d r hr
local notation "μₓ" => domainMeasure (ball (0 : Domain) 1)

def values (q : Values (rank := rank) (0 : Domain) 1) : Values (rank := rank) (0 : Domain) 1 :=
  C2ChartOneForm.values w hw q

def gradients (q : Values (rank := rank) (0 : Domain) 1)
    (D : Gradients (rank := rank) (0 : Domain) 1) : Gradients (rank := rank) (0 : Domain) 1 :=
  C2ChartOneForm.derivatives w hw q D

theorem weak_gradients (q : Values (rank := rank) (0 : Domain) 1)
    (D : Gradients (rank := rank) (0 : Domain) 1)
    (hD : ∀ i, WeakGradient (ball (0 : Domain) 1) (q i) (D i)) :
    ∀ i, WeakGradient (ball (0 : Domain) 1) (values d r hr q i) (gradients d r hr q D i) :=
  C2ChartOneForm.weakGradient w hw RescaledNeumannSmallness.unitPositive q D hD

theorem two_eq (q : Values (rank := rank) (0 : Domain) 1) :
    WeakConnectionSobolev.valueTwo (values d r hr q)=
      C2ChartOneForm.valueL w hw 2 (by norm_num) (WeakConnectionSobolev.valueTwo q) := by
  apply Lp.ext
  filter_upwards [WeakConnectionSobolev.valueTwo_ae (values d r hr q),
    ae_all_iff.mpr (fun i => WeakSobolevClosed.coefficientProjection_ae (ball (0 : Domain) 1) i
      (C2ChartOneForm.valueL w hw 2 (by norm_num) (WeakConnectionSobolev.valueTwo q)))] with x hv hp
  exact hv.trans (PiLp.ext hp)

theorem tensor_eq (q : Values (rank := rank) (0 : Domain) 1)
    (D : Gradients (rank := rank) (0 : Domain) 1) :
    gradientTensor (gradients d r hr q D)=
      C2ChartOneForm.gradient w hw (WeakConnectionSobolev.valueTwo q) (gradientTensor D) := by
  apply Lp.ext
  filter_upwards [HilbertArrayLp.assemble_ae μₓ 2 (gradients d r hr q D),
    ae_all_iff.mpr (fun i => C2ChartOneForm.row_ae μₓ i
      (C2ChartOneForm.gradient w hw (WeakConnectionSobolev.valueTwo q) (gradientTensor D)))] with x hv hp
  exact hv.trans (PiLp.ext hp)

def four (a : Lp (CoefficientFiber rank) 4 μₓ) : Lp (CoefficientFiber rank) 4 μₓ :=
  C2ChartOneForm.valueL w hw 4 (by norm_num) a

theorem four_compatible (q : Values (rank := rank) (0 : Domain) 1)
    (a : Lp (CoefficientFiber rank) 4 μₓ) (ha : a =ᵐ[μₓ] coefficientField q) :
    four d r hr a =ᵐ[μₓ] coefficientField (values d r hr q) := by
  have hsource : a =ᵐ[μₓ] WeakConnectionSobolev.valueTwo q :=
    ha.trans (WeakConnectionSobolev.valueTwo_ae q).symm
  have htarget : four d r hr a =ᵐ[μₓ] WeakConnectionSobolev.valueTwo (values d r hr q) := by
    rw [two_eq]
    filter_upwards [C2ChartOneForm.valueL_ae w hw 4 (by norm_num) a,
      C2ChartOneForm.valueL_ae w hw 2 (by norm_num) (WeakConnectionSobolev.valueTwo q),
      (NonlinearChartRestriction.quasiFrom (w).toWindow
        (NonlinearChartSobolev.image_measure_le (w).toWindow hw)).ae hsource] with x h4 h2 hs
    exact h4.trans ((congrArg (NonlinearChartDifferential.action (fderiv ℝ (w).chart x)) hs).trans h2.symm)
  exact htarget.trans (WeakConnectionSobolev.valueTwo_ae (values d r hr q))

/-- Every norm constant below is the norm or compact bound of an actual
constructed linear transport operator. -/
def valueBound (p : ℝ≥0∞) [Fact (1≤p)] (hp : p≠(⊤ : ℝ≥0∞)) : ℝ :=
  ‖C2ChartOneForm.valueL (rank := rank) w hw p hp‖

def principalBound : ℝ := CompactChartOperator.bound (w).toWindow (principalField (rank := rank) w)*
  NonlinearChartLp.pullBound (w).toWindow 2

def lowerBound : ℝ := CompactChartOperator.bound (w).toWindow (lowerField (rank := rank) w)*
  NonlinearChartLp.pullBound (w).toWindow 2

theorem valueBound_nonneg (p : ℝ≥0∞) [Fact (1≤p)] (hp : p≠(⊤ : ℝ≥0∞)) :
    0≤valueBound (rank := rank) d r hr p hp := norm_nonneg _

theorem principalBound_nonneg : 0≤principalBound (rank := rank) d r hr :=
  mul_nonneg (CompactChartOperator.bound_nonneg _ _) ENNReal.toReal_nonneg

theorem lowerBound_nonneg : 0≤lowerBound (rank := rank) d r hr :=
  mul_nonneg (CompactChartOperator.bound_nonneg _ _) ENNReal.toReal_nonneg

theorem norm_two_le (q : Values (rank := rank) (0 : Domain) 1) :
    ‖WeakConnectionSobolev.valueTwo (values d r hr q)‖≤
      valueBound (rank := rank) d r hr 2 (by norm_num)*‖WeakConnectionSobolev.valueTwo q‖ := by
  rw [two_eq]
  exact (C2ChartOneForm.valueL w hw 2 (by norm_num)).le_opNorm _

theorem norm_four_le (a : Lp (CoefficientFiber rank) 4 μₓ) :
    ‖four d r hr a‖≤valueBound (rank := rank) d r hr 4 (by norm_num)*‖a‖ :=
  (C2ChartOneForm.valueL w hw 4 (by norm_num)).le_opNorm a

theorem norm_tensor_le (q : Values (rank := rank) (0 : Domain) 1)
    (D : Gradients (rank := rank) (0 : Domain) 1) :
    ‖gradientTensor (gradients d r hr q D)‖≤
      principalBound (rank := rank) d r hr*‖gradientTensor D‖+
        lowerBound (rank := rank) d r hr*‖WeakConnectionSobolev.valueTwo q‖ := by
  rw [tensor_eq]
  exact C2ChartOneForm.norm_gradient_le w hw _ _

/-- The literal principal-plus-lower formula contains all first and
second derivatives of the inverse collar. -/
theorem tensor_ae (q : Values (rank := rank) (0 : Domain) 1)
    (D : Gradients (rank := rank) (0 : Domain) 1) :
    gradientTensor (gradients d r hr q D) =ᵐ[μₓ] fun x =>
      principal (jacobian w x) (gradientTensor D ((SmallMetricBoundaryCollar.homeomorph d r hr).symm x))+
        lower (hessian w x) (WeakConnectionSobolev.valueTwo q ((SmallMetricBoundaryCollar.homeomorph d r hr).symm x)) := by
  rw [tensor_eq]
  have h := C2ChartOneForm.gradient_ae w hw (WeakConnectionSobolev.valueTwo q) (gradientTensor D)
  change C2ChartOneForm.gradient w hw (WeakConnectionSobolev.valueTwo q) (gradientTensor D) =ᵐ[μₓ] _ at h
  simpa only [CollarSobolevWindow.backward_point] using h

theorem weak_curvature (q : Values (rank := rank) (0 : Domain) 1)
    (D : Gradients (rank := rank) (0 : Domain) 1)
    (hD : ∀ i, WeakGradient (ball (0 : Domain) 1) (q i) (D i)) :
    WeakExterior.WeakCurvature (ball (0 : Domain) 1)
      (WeakConnectionSobolev.valueTwo (values d r hr q))
      (C2ChartWeakCurvature.curvature w hw RescaledNeumannSmallness.unitPositive q D hD) := by
  rw [two_eq]
  exact C2ChartWeakCurvature.weakCurvature w hw RescaledNeumannSmallness.unitPositive q D hD

theorem curvature_eq (q : Values (rank := rank) (0 : Domain) 1)
    (D : Gradients (rank := rank) (0 : Domain) 1)
    (hD : ∀ i, WeakGradient (ball (0 : Domain) 1) (q i) (D i)) :
    WeakConnectionSobolev.curvature 0 RescaledNeumannSmallness.unitPositive
      (values d r hr q) (gradients d r hr q D) (weak_gradients d r hr q D hD)=
      C2ChartWeakCurvature.curvature w hw RescaledNeumannSmallness.unitPositive q D hD :=
  WeakExterior.weakCurvature_unique _ _ _
    (WeakConnectionSobolev.weakCurvature 0 RescaledNeumannSmallness.unitPositive _ _ _)
    (weak_curvature d r hr q D hD)

theorem norm_curvature_le (q : Values (rank := rank) (0 : Domain) 1)
    (D : Gradients (rank := rank) (0 : Domain) 1)
    (hD : ∀ i, WeakGradient (ball (0 : Domain) 1) (q i) (D i)) :
    ‖WeakConnectionSobolev.curvature 0 RescaledNeumannSmallness.unitPositive
      (values d r hr q) (gradients d r hr q D) (weak_gradients d r hr q D hD)‖≤
      principalBound (rank := rank) d r hr*
        ‖WeakConnectionSobolev.curvature 0 RescaledNeumannSmallness.unitPositive q D hD‖ := by
  rw [curvature_eq]
  exact CompactChartOperator.norm_pullL_le (w).toWindow (principalField w) (principalField_continuousOn w)
    (NonlinearChartSobolev.image_measure_le (w).toWindow hw) 2 (by norm_num) _

end
end YangMillsUniqueness.Geometry.CollarOneFormSobolev
