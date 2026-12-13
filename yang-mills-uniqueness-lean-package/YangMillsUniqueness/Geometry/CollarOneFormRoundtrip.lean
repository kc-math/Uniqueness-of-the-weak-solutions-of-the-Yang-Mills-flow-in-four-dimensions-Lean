import YangMillsUniqueness.Geometry.CollarH1OrbitTransport

/-! The two actual L2 covector pullbacks for the constructed collar are
inverse operators. This retains the differential of the inverse map;
composition of coefficient values alone would not suffice. -/

namespace YangMillsUniqueness.Geometry.CollarOneFormRoundtrip
noncomputable section
open MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment NonlinearChartDifferential
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem action_comp (L M : Domain →L[ℝ] Domain) (A : CoefficientFiber rank) :
    action L (action M A)=action (M.comp L) A := by
  have hM (i b : Fin 4) : M (L (EuclideanSpace.single i 1)) b=
      ∑ a : Fin 4, L (EuclideanSpace.single i 1) a*M (EuclideanSpace.single a 1) b := by
    have he := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (L (EuclideanSpace.single i 1))
    conv_lhs => rw [← he,map_sum]
    simp only [map_smul,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr]
    change (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) b)
      (∑ a : Fin 4, L (EuclideanSpace.single i 1) a • M (EuclideanSpace.single a 1))=_
    rw [map_sum]
    rfl
  ext i
  simp only [action_apply,ContinuousLinearMap.comp_apply,hM,
    Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm]

theorem action_id (A : CoefficientFiber rank) : action (ContinuousLinearMap.id ℝ Domain) A=A := by
  ext i
  simp [action_apply,PiLp.single_apply]

variable {B : MetricRadialTransverse.Coefficients}
  (d : SmallMetricBoundaryCollar.Data B) (r : ℝ) (hr : |r|<d.radius)
local notation "fw" => CollarSobolevWindow.forward d r hr
local notation "bw" => CollarSobolevWindow.backward d r hr
local notation "hf" => CollarSobolevWindow.forward_image_subset d r hr
local notation "hb" => CollarSobolevWindow.backward_image_subset d r hr
local notation "H" => SmallMetricBoundaryCollar.homeomorph d r hr
local notation "μ₁" => domainMeasure (ball (0 : Domain) 1)

theorem backward_forward (A : Lp (CoefficientFiber rank) 2 μ₁) :
    C2ChartOneForm.valueL bw hb 2 (by norm_num) (CollarH1OrbitTransport.oneForm d r hr A)=A := by
  apply Lp.ext
  have hsource := (CollarSobolevWindow.backward_quasi d r hr).ae (CollarH1OrbitTransport.oneForm_ae d r hr A)
  simp only [CollarSobolevWindow.backward_point] at hsource
  filter_upwards [C2ChartOneForm.valueL_ae bw hb 2 (by norm_num) (CollarH1OrbitTransport.oneForm d r hr A),
    hsource] with x ht hs
  rw [CollarSobolevWindow.backward_point] at ht
  rw [ht,hs]
  change action (fderiv ℝ (bw).chart x)
    (action (fderiv ℝ (fw).chart ((H).symm x)) (A ((H) ((H).symm x))))=A x
  rw [(H).apply_symm_apply,action_comp]
  have hd : (fderiv ℝ (fw).chart ((H).symm x)).comp (fderiv ℝ (bw).chart x)=
      ContinuousLinearMap.id ℝ Domain :=
    (bw).toWindow.inverse_derivative (mem_univ x)
  rw [hd,action_id]

theorem forward_backward (A : Lp (CoefficientFiber rank) 2 μ₁) :
    CollarH1OrbitTransport.oneForm d r hr (C2ChartOneForm.valueL bw hb 2 (by norm_num) A)=A := by
  apply Lp.ext
  have hsource := (CollarSobolevWindow.forward_quasi d r hr).ae
    (C2ChartOneForm.valueL_ae bw hb 2 (by norm_num) A)
  simp only [CollarSobolevWindow.forward_point,CollarSobolevWindow.backward_point] at hsource
  filter_upwards [CollarH1OrbitTransport.oneForm_ae d r hr (C2ChartOneForm.valueL bw hb 2 (by norm_num) A),
    hsource] with x ht hs
  rw [ht,hs]
  change action (fderiv ℝ (fw).chart x)
    (action (fderiv ℝ (bw).chart ((H) x)) (A ((H).symm ((H) x))))=A x
  rw [(H).symm_apply_apply,action_comp]
  have hd : (fderiv ℝ (bw).chart ((H) x)).comp (fderiv ℝ (fw).chart x)=
      ContinuousLinearMap.id ℝ Domain :=
    (fw).toWindow.inverse_derivative (mem_univ x)
  rw [hd,action_id]

end
end YangMillsUniqueness.Geometry.CollarOneFormRoundtrip
