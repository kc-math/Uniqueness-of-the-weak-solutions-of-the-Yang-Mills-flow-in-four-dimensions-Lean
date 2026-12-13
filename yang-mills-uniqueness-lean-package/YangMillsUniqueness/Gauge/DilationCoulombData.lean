import YangMillsUniqueness.Gauge.CurvatureDilation
import YangMillsUniqueness.Analysis.ContinuousBallLp
import YangMillsUniqueness.Spatial.SmallGaugeZero

/-!
# Actual Lp connection and curvature paths for static gauge fixing

The C1 inward-dilation family gives continuous physical Lp values, first
derivatives and curvature on a Euclidean ball. All fields are constructed
from their actual coordinate formulas, including at the zero endpoint.
The four-dimensional L2 curvature norm never increases on [0,1].
-/

namespace YangMillsUniqueness.Gauge.DilationCoulombData

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment HilbertCurvature
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ}

def valueField (A : MatrixConnection rank) (c : Domain) (t : ℝ) (x : Domain) : CoefficientFiber rank :=
  WithLp.toLp 2 (CurvatureDilation.connection A c t x)

def gradientField (A : MatrixConnection rank) (c : Domain) (t : ℝ) (i : Fin 4)
    (x : Domain) : CoefficientFiber rank :=
  WithLp.toLp 2 (fun j => CoordinateCurvature.derivativeArray (CurvatureDilation.connection A c t) x j i)

def tensorField (A : MatrixConnection rank) (x : Domain) : TensorFiber rank :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => CoordinateCurvature.curvature A x i j))

theorem joint_dilate (c : Domain) : Continuous (fun z : ℝ × Domain => LpDilation.dilate c z.1 z.2) := by
  unfold LpDilation.dilate
  exact continuous_const.add (continuous_fst.smul (continuous_snd.sub continuous_const))

theorem joint_value (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) (c : Domain) :
    Continuous (fun z : ℝ × Domain => valueField A c z.1 z.2) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  exact continuous_fst.smul ((hA i).continuous.comp (joint_dilate c))

theorem continuous_tensorField (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) : Continuous (tensorField A) := by
  have h := CoordinateCurvature.continuous_curvature A hA
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi (fun j => (continuous_apply j).comp ((continuous_apply i).comp h)))

theorem joint_gradient (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) (c : Domain) (i : Fin 4) :
    Continuous (fun z : ℝ × Domain => gradientField A c z.1 i z.2) := by
  have hb : Continuous (fun x => WithLp.toLp 2
      (fun j => CoordinateCurvature.derivativeArray A x j i)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun j =>
      (continuous_apply i).comp ((continuous_apply j).comp (CoordinateCurvature.continuous_derivativeArray A hA))))
  have he : (fun z : ℝ × Domain => gradientField A c z.1 i z.2) =
      (fun z => z.1^2 • WithLp.toLp 2 (fun j => CoordinateCurvature.derivativeArray A (LpDilation.dilate c z.1 z.2) j i)) := by
    funext z
    ext j
    exact CurvatureDilation.derivativeArray_connection A c z.1
      (fun j => (hA j).differentiable (by simp)) z.2 j i
  rw [he]
  exact (continuous_fst.pow 2).smul (hb.comp (joint_dilate c))

theorem joint_curvature (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) (c : Domain) :
    Continuous (fun z : ℝ × Domain => tensorField (CurvatureDilation.connection A c z.1) z.2) := by
  have he : (fun z : ℝ × Domain => tensorField (CurvatureDilation.connection A c z.1) z.2) =
      (fun z => z.1^2 • tensorField A (LpDilation.dilate c z.1 z.2)) := by
    funext z
    ext i j
    exact CurvatureDilation.curvature_connection A c z.1
      (fun i => (hA i).differentiable (by simp)) z.2 i j
  rw [he]
  exact (continuous_fst.pow 2).smul ((continuous_tensorField A hA).comp (joint_dilate c))

variable (A : MatrixConnection rank) (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) (c : Domain) (r : ℝ)

def value (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ) : Lp (CoefficientFiber rank) p (domainMeasure (ball c r)) :=
  ((SmoothBallMultiplier.memLp_top_ball_of_continuous c r
    ((joint_value A hA c).comp (continuous_const.prodMk continuous_id))).mono_exponent le_top).toLp
      (valueField A c t)

theorem value_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ) :
    value A hA c r p t =ᵐ[domainMeasure (ball c r)] valueField A c t := MemLp.coeFn_toLp _

def gradient (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ) (i : Fin 4) :
    Lp (CoefficientFiber rank) p (domainMeasure (ball c r)) :=
  ((SmoothBallMultiplier.memLp_top_ball_of_continuous c r
    ((joint_gradient A hA c i).comp (continuous_const.prodMk continuous_id))).mono_exponent le_top).toLp
      (gradientField A c t i)

theorem gradient_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ) (i : Fin 4) :
    gradient A hA c r p t i =ᵐ[domainMeasure (ball c r)] gradientField A c t i := MemLp.coeFn_toLp _

def curvature (t : ℝ) : Lp (TensorFiber rank) 2 (domainMeasure (ball c r)) :=
  ((SmoothBallMultiplier.memLp_top_ball_of_continuous c r
    ((joint_curvature A hA c).comp (continuous_const.prodMk continuous_id))).mono_exponent le_top).toLp
      (tensorField (CurvatureDilation.connection A c t))

theorem curvature_ae (t : ℝ) : curvature A hA c r t =ᵐ[domainMeasure (ball c r)]
    tensorField (CurvatureDilation.connection A c t) := MemLp.coeFn_toLp _

theorem continuous_value (p : ℝ≥0∞) [Fact (1 ≤ p)] : Continuous (value A hA c r p) :=
  ContinuousBallLp.continuous_of_ae_eq c r (valueField A c)
    ((joint_value A hA c).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    (value A hA c r p) (value_ae A hA c r p)

theorem continuous_gradient (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin 4) :
    Continuous (fun t => gradient A hA c r p t i) :=
  ContinuousBallLp.continuous_of_ae_eq c r (fun t => gradientField A c t i)
    ((joint_gradient A hA c i).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    (fun t => gradient A hA c r p t i) (fun t => gradient_ae A hA c r p t i)

theorem continuous_curvature : Continuous (curvature A hA c r) :=
  ContinuousBallLp.continuous_of_ae_eq c r
    (fun t => tensorField (CurvatureDilation.connection A c t))
    ((joint_curvature A hA c).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    (curvature A hA c r) (curvature_ae A hA c r)

/-- The supplied curvature path is the actual distributional curvature
of the supplied physical L2 connection, rather than independent data. -/
theorem weakCurvature (t : ℝ) :
    WeakExterior.WeakCurvature (ball c r) (value A hA c r 2 t) (curvature A hA c r t) := by
  have hw (i : Fin 4) : WeakGradient (ball c r) (fun x => value A hA c r 2 t x i)
      (gradient A hA c r 2 t i) := by
    apply SmoothWeakGradient.weakGradient_congr
      (SmoothWeakGradient.weakGradient_coordinateGradient
        (CurvatureDilation.contDiff_connection A c t hA i) (ball c r))
    · filter_upwards [value_ae A hA c r 2 t] with x hx
      exact (congrArg (fun v : CoefficientFiber rank => v i) hx).symm
    · exact (gradient_ae A hA c r 2 t i).mono fun x hx => hx.symm
  have hc := WeakExterior.weakCurl_of_component_gradients (value A hA c r 2 t)
    (fun i => gradient A hA c r 2 t i) hw
  apply hc.congr (EventuallyEq.refl _ _) ?_
  filter_upwards [curvature_ae A hA c r t, value_ae A hA c r 2 t,
    ae_all_iff.mpr (gradient_ae A hA c r 2 t)] with x hF hv hd
  ext i j
  change gradient A hA c r 2 t j x i-gradient A hA c r 2 t i x j =
    curvature A hA c r t x i j-⁅value A hA c r 2 t x i, value A hA c r 2 t x j⁆
  rw [hd i, hd j, hF, hv]
  change CoordinateCurvature.derivativeArray (CurvatureDilation.connection A c t) x i j-
    CoordinateCurvature.derivativeArray (CurvatureDilation.connection A c t) x j i =
      CoordinateCurvature.curvature (CurvatureDilation.connection A c t) x i j-
        ⁅CurvatureDilation.connection A c t x i, CurvatureDilation.connection A c t x j⁆
  rw [CoordinateCurvature.curvature]
  abel

theorem norm_curvature_sq (t : ℝ) : ‖curvature A hA c r t‖^2 =
    2*CurvatureDilation.energy (CurvatureDilation.connection A c t) c r :=
  HilbertCurvature.norm_tensor_sq_eq_twice_form_energy _ _ _ (curvature_ae A hA c r t)

theorem norm_curvature_le (hr : 0 ≤ r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖curvature A hA c r t‖ ≤ ‖curvature A hA c r 1‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_curvature_sq, norm_curvature_sq, CurvatureDilation.connection_one]
  exact mul_le_mul_of_nonneg_left (CurvatureDilation.energy_connection_le_of_mem_Icc A hA c hr ht) (by norm_num)

@[simp] theorem value_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] : value A hA c r p 0 = 0 := by
  apply Lp.ext
  filter_upwards [value_ae A hA c r p 0, Lp.coeFn_zero (CoefficientFiber rank) p (domainMeasure (ball c r))] with x hx hz
  rw [hx, hz]
  ext i
  simp [valueField]

@[simp] theorem curvature_zero : curvature A hA c r 0 = 0 := by
  apply norm_eq_zero.mp
  have h := norm_curvature_sq A hA c r 0
  rw [CurvatureDilation.connection_zero, CurvatureDilation.energy_zero, mul_zero] at h
  nlinarith [norm_nonneg (curvature A hA c r 0)]

@[simp] theorem gradient_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin 4) :
    gradient A hA c r p 0 i = 0 := by
  apply Lp.ext
  filter_upwards [gradient_ae A hA c r p 0 i,
    Lp.coeFn_zero (CoefficientFiber rank) p (domainMeasure (ball c r))] with x hx hz
  rw [hx, hz]
  ext j
  simp [gradientField, CoordinateCurvature.derivativeArray]

end
end YangMillsUniqueness.Gauge.DilationCoulombData
