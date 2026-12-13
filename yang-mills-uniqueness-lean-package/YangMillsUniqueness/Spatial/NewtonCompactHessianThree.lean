import YangMillsUniqueness.Spatial.NewtonCompactHessianIdentity
import YangMillsUniqueness.Spatial.NewtonRegularizedThree
import YangMillsUniqueness.Spatial.HilbertArrayLp

/-!
# Actual whole-space cubic Hessian estimate for compact smooth potentials

The regularized Hessians applied to minus Delta w are uniformly L3 and
converge pointwise to 4 pi squared times the actual Hessian of w. Fatou
gives the true Hessian estimate. Finite Euclidean assembly also controls
the entire genuine Hessian tensor, with an explicit finite constant.
-/

namespace YangMillsUniqueness.Spatial.NewtonCompactHessianThree
noncomputable section
open MeasureTheory Geometry Set Metric Filter Function
open WeakCoulombAlignment NewtonFundamentalSolutionDistribution NewtonCompactHessianIdentity
open scoped ENNReal NNReal Topology ContDiff Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

def coefficientConstant : ℝ := NewtonRegularizedThree.constant/(4*Real.pi^2)
def constant : ℝ := 16*coefficientConstant

theorem coefficientConstant_nonneg : 0 ≤ coefficientConstant := by
  exact div_nonneg NewtonRegularizedThree.constant_nonneg (by positivity)

theorem constant_nonneg : 0 ≤ constant := mul_nonneg (by norm_num) coefficientConstant_nonneg

theorem scaled_hessian_eLpNorm_le (w : Domain → ℝ)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hs : HasCompactSupport w) (i j : Fin 4) :
    eLpNorm (fun x => (4*Real.pi^2)*second w i j x) 3 (volume : Measure Domain) ≤
      ENNReal.ofReal NewtonRegularizedThree.constant*eLpNorm (laplacian w) 3 volume := by
  let f : Domain → ℝ := fun x => -laplacian w x
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := (smooth_laplacian hw).neg
  have hsf : HasCompactSupport f := (compact_laplacian hs).neg
  have hF (n : ℕ) := (NewtonRegularizedThree.convolution_memLp_three (scale_pos n) f hf hsf i j).aestronglyMeasurable
  have hlim : ∀ᵐ x ∂(volume : Measure Domain),
      Tendsto (fun n => NewtonRegularizedL2Scalar.convolution (scale n) i j f x) atTop
        (𝓝 ((4*Real.pi^2)*second w i j x)) :=
    Eventually.of_forall fun x => convolution_neg_laplacian_tendsto w hw hs i j x
  calc
    _ ≤ atTop.liminf (fun n => eLpNorm (NewtonRegularizedL2Scalar.convolution (scale n) i j f) 3 volume) :=
      Lp.eLpNorm_lim_le_liminf_eLpNorm hF _
        (aestronglyMeasurable_of_tendsto_ae atTop hF hlim) hlim
    _ ≤ atTop.liminf (fun _ : ℕ => ENNReal.ofReal NewtonRegularizedThree.constant*eLpNorm f 3 volume) :=
      liminf_le_liminf (Eventually.of_forall fun n => NewtonRegularizedThree.eLpNorm_convolution_le (scale_pos n) f hf hsf i j)
    _ = _ := by
      rw [liminf_const]
      congr 1
      exact eLpNorm_neg (laplacian w) 3 volume

/-- Every actual classical Hessian coefficient has its uniform L3 estimate. -/
theorem coefficient_eLpNorm_le (w : Domain → ℝ)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hs : HasCompactSupport w) (i j : Fin 4) :
    eLpNorm (second w i j) 3 (volume : Measure Domain) ≤
      ENNReal.ofReal coefficientConstant*eLpNorm (laplacian w) 3 volume := by
  have hmass : 0 < 4*Real.pi^2 := by positivity
  have hm0 : ENNReal.ofReal (4*Real.pi^2) ≠ 0 := (ENNReal.ofReal_pos.mpr hmass).ne'
  have hb := scaled_hessian_eLpNorm_le w hw hs i j
  have he : eLpNorm (fun x => (4*Real.pi^2)*second w i j x) 3 volume =
      ENNReal.ofReal (4*Real.pi^2)*eLpNorm (second w i j) 3 volume := by
    have hc := eLpNorm_const_smul (4*Real.pi^2 : ℝ) (second w i j) (3 : ℝ≥0∞) (volume : Measure Domain)
    change eLpNorm (fun x => (4*Real.pi^2) • second w i j x) 3 volume = _ at hc
    simpa only [smul_eq_mul,← ofReal_norm,Real.norm_of_nonneg hmass.le] using hc
  rw [he] at hb
  calc
    _ = (ENNReal.ofReal (4*Real.pi^2))⁻¹*
        (ENNReal.ofReal (4*Real.pi^2)*eLpNorm (second w i j) 3 volume) := by
      rw [← mul_assoc,ENNReal.inv_mul_cancel hm0 ENNReal.ofReal_ne_top,one_mul]
    _ ≤ (ENNReal.ofReal (4*Real.pi^2))⁻¹*
        (ENNReal.ofReal NewtonRegularizedThree.constant*eLpNorm (laplacian w) 3 volume) := mul_le_mul_right hb _
    _ = _ := by
      rw [coefficientConstant,ENNReal.ofReal_div_of_pos hmass]
      simp only [div_eq_mul_inv]
      ac_rfl

def laplacianL3 (w : Domain → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hs : HasCompactSupport w) :
    Lp ℝ 3 (volume : Measure Domain) :=
  ((smooth_laplacian hw).continuous.memLp_of_hasCompactSupport (p := (3 : ℝ≥0∞)) (compact_laplacian hs)).toLp _

theorem laplacianL3_ae (w : Domain → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hs : HasCompactSupport w) :
    laplacianL3 w hw hs =ᵐ[volume] laplacian w := MemLp.coeFn_toLp _

def coefficientL3 (w : Domain → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hs : HasCompactSupport w) (i j : Fin 4) :
    Lp ℝ 3 (volume : Measure Domain) :=
  ((smooth_second hw i j).continuous.memLp_of_hasCompactSupport (p := (3 : ℝ≥0∞)) (compact_second hs i j)).toLp _

theorem coefficientL3_ae (w : Domain → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hs : HasCompactSupport w) (i j : Fin 4) :
    coefficientL3 w hw hs i j =ᵐ[volume] second w i j := MemLp.coeFn_toLp _

theorem norm_coefficientL3_le (w : Domain → ℝ)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hs : HasCompactSupport w) (i j : Fin 4) :
    ‖coefficientL3 w hw hs i j‖ ≤ coefficientConstant*‖laplacianL3 w hw hs‖ := by
  have hi : eLpNorm (laplacian w) 3 (volume : Measure Domain) ≠ ⊤ := ((smooth_laplacian hw).continuous.memLp_of_hasCompactSupport
    (p := (3 : ℝ≥0∞)) (compact_laplacian hs)).eLpNorm_ne_top
  have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi) (coefficient_eLpNorm_le w hw hs i j)
  simpa only [coefficientL3,laplacianL3,Lp.norm_toLp,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal coefficientConstant_nonneg] using hn

abbrev HessianFiber := HilbertArrayLp.Array (Fin 4) (HilbertArrayLp.Array (Fin 4) ℝ)

def hessian (w : Domain → ℝ) (x : Domain) : HessianFiber :=
  WithLp.toLp 2 (fun i : Fin 4 => WithLp.toLp 2 (fun j : Fin 4 => second w i j x))

def rowL3 (w : Domain → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hs : HasCompactSupport w) (i : Fin 4) :
    Lp (HilbertArrayLp.Array (Fin 4) ℝ) 3 (volume : Measure Domain) :=
  HilbertArrayLp.assemble volume 3 (coefficientL3 w hw hs i)

def hessianL3 (w : Domain → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hs : HasCompactSupport w) :
    Lp HessianFiber 3 (volume : Measure Domain) := HilbertArrayLp.assemble volume 3 (rowL3 w hw hs)

theorem rowL3_ae (w : Domain → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hs : HasCompactSupport w) (i : Fin 4) :
    rowL3 w hw hs i =ᵐ[volume] fun x => WithLp.toLp 2 (fun j : Fin 4 => second w i j x) := by
  filter_upwards [HilbertArrayLp.assemble_ae volume 3 (coefficientL3 w hw hs i),
    ae_all_iff.mpr (fun j => coefficientL3_ae w hw hs i j)] with x hx hc
  exact hx.trans (PiLp.ext hc)

theorem hessianL3_ae (w : Domain → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hs : HasCompactSupport w) :
    hessianL3 w hw hs =ᵐ[volume] hessian w := by
  filter_upwards [HilbertArrayLp.assemble_ae volume 3 (rowL3 w hw hs),
    ae_all_iff.mpr (fun i => rowL3_ae w hw hs i)] with x hx hr
  exact hx.trans (PiLp.ext hr)

theorem norm_rowL3_le (w : Domain → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hs : HasCompactSupport w) (i : Fin 4) :
    ‖rowL3 w hw hs i‖ ≤ 4*coefficientConstant*‖laplacianL3 w hw hs‖ := by
  calc
    _ ≤ ∑ j : Fin 4, ‖coefficientL3 w hw hs i j‖ := HilbertArrayLp.norm_assemble_le_sum volume 3 _
    _ ≤ ∑ _j : Fin 4, coefficientConstant*‖laplacianL3 w hw hs‖ :=
      Finset.sum_le_sum fun j _ => norm_coefficientL3_le w hw hs i j
    _ = _ := by simp; ring

/-- The actual full Euclidean Hessian tensor has a genuine uniform global L3 estimate. -/
theorem norm_hessianL3_le (w : Domain → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hs : HasCompactSupport w) :
    ‖hessianL3 w hw hs‖ ≤ constant*‖laplacianL3 w hw hs‖ := by
  calc
    _ ≤ ∑ i : Fin 4, ‖rowL3 w hw hs i‖ := HilbertArrayLp.norm_assemble_le_sum volume 3 _
    _ ≤ ∑ _i : Fin 4, 4*coefficientConstant*‖laplacianL3 w hw hs‖ :=
      Finset.sum_le_sum fun i _ => norm_rowL3_le w hw hs i
    _ = _ := by simp [constant]; ring

theorem hessian_memLp_three (w : Domain → ℝ)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hs : HasCompactSupport w) :
    MemLp (hessian w) 3 (volume : Measure Domain) := (Lp.memLp (hessianL3 w hw hs)).ae_eq (hessianL3_ae w hw hs)

theorem hessian_eLpNorm_le (w : Domain → ℝ)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hs : HasCompactSupport w) :
    eLpNorm (hessian w) 3 (volume : Measure Domain) ≤ ENNReal.ofReal constant*eLpNorm (laplacian w) 3 volume := by
  have hb := ENNReal.ofReal_le_ofReal (norm_hessianL3_le w hw hs)
  rw [ENNReal.ofReal_mul constant_nonneg,ofReal_norm,ofReal_norm,
    Lp.enorm_def,Lp.enorm_def,eLpNorm_congr_ae (hessianL3_ae w hw hs),
    eLpNorm_congr_ae (laplacianL3_ae w hw hs)] at hb
  exact hb

end
end YangMillsUniqueness.Spatial.NewtonCompactHessianThree
