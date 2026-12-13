import YangMillsUniqueness.Spatial.PreparedNeumannPath
import YangMillsUniqueness.Spatial.SmoothH1ConnectionData
import YangMillsUniqueness.Gauge.SmoothFamilyLpCurvature
import YangMillsUniqueness.Gauge.DilationCoulombData

/-!
# Actual continuous prepared dilation data with curvature control

The genuine inward dilation is jointly smooth. Explicit exponential
boundary preparation gives a jointly smooth zero-normal proper-Lie-valued
family. Its connection and curvature L2 classes are strongly continuous,
have the actual weak curvature equation and vanish at the starting point.
The curvature norm never exceeds the original physical curvature norm on
[0,1]. No openness or gauge-existence assumption is used.
-/

namespace YangMillsUniqueness.Spatial.PreparedDilationData
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}

def dilation (A : MatrixConnection rank) (t : ℝ) : MatrixConnection rank :=
  Gauge.CurvatureDilation.connection A 0 t

theorem dilation_joint_contDiff (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × EuclideanFour => dilation A z.1 z.2 i) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × EuclideanFour => LpDilation.dilate 0 z.1 z.2) :=
    contDiff_const.add (contDiff_fst.smul (contDiff_snd.sub contDiff_const))
  exact contDiff_fst.smul ((hA i).comp hd)

theorem dilation_smooth (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) (t : ℝ) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => dilation A t x i) :=
  PreparedNeumannPath.smooth_at_parameter (dilation A) (dilation_joint_contDiff A hA) t i

theorem dilation_mem_lie (G : ClosedMatrixGroup rank) (A : MatrixConnection rank)
    (hLie : ∀ x i, A x i ∈ G.lie) (t : ℝ) (x : EuclideanFour) (i : Fin 4) :
    dilation A t x i ∈ G.lie := G.lie.smul_mem _ (hLie _ i)

def family (r : ℝ) (A : MatrixConnection rank) (t : ℝ) : MatrixConnection rank :=
  BoundaryGaugePreparation.prepared r (dilation A t)

theorem family_joint_contDiff (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × EuclideanFour => family r A z.1 z.2 i) :=
  PreparedNeumannPath.prepared_joint_contDiff (dilation A) (dilation_joint_contDiff A hA) i

theorem family_smooth (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) (t : ℝ) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => family r A t x i) :=
  Gauge.SmoothFamilyLpCurvature.smooth_at (family r A) (family_joint_contDiff A hA) t i

theorem family_mem_lie (G : ClosedMatrixGroup rank) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (hLie : ∀ x i, A x i ∈ G.lie) (t : ℝ) (x : EuclideanFour) (i : Fin 4) :
    family r A t x i ∈ G.lie :=
  PreparedNeumannPath.prepared_mem_lie G (dilation A t) (dilation_smooth A hA t)
    (dilation_mem_lie G A hLie t) x i

theorem family_normal_zero (hr : 0 < r) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) (t : ℝ)
    {x : EuclideanFour} (hx : x ∈ sphere 0 r) : NormalBallCurrent.normalContraction 0 (family r A t) x=0 :=
  BoundaryGaugePreparation.prepared_normal_zero hr (dilation A t) (dilation_smooth A hA t) hx

@[simp] theorem family_zero (r : ℝ) (A : MatrixConnection rank) : family r A 0=0 := by
  rw [family,dilation,Gauge.CurvatureDilation.connection_zero,BoundaryGaugePreparation.prepared_zero]

@[simp] theorem family_one (r : ℝ) (A : MatrixConnection rank) :
    family r A 1=BoundaryGaugePreparation.prepared r A := by
  rw [family,dilation,Gauge.CurvatureDilation.connection_one]

def value (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) (r : ℝ) (t : ℝ) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)) :=
  Gauge.SmoothFamilyLpCurvature.value 0 r (family r A) (family_joint_contDiff A hA) t

def curvature (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) (r : ℝ) (t : ℝ) :
    Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball (0 : Domain) r)) :=
  Gauge.SmoothFamilyLpCurvature.curvature 0 r (family r A) (family_joint_contDiff A hA) t

theorem continuous_value (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) (r : ℝ) : Continuous (value A hA r) :=
  Gauge.SmoothFamilyLpCurvature.continuous_value 0 r (family r A) (family_joint_contDiff A hA)

theorem continuous_curvature (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) (r : ℝ) : Continuous (curvature A hA r) :=
  Gauge.SmoothFamilyLpCurvature.continuous_curvature 0 r (family r A) (family_joint_contDiff A hA)

theorem value_ae (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) (r t : ℝ) :
    value A hA r t =ᵐ[domainMeasure (ball (0 : Domain) r)] Gauge.SmoothConnectionGauge.valueField (family r A t) :=
  Gauge.SmoothConnectionGauge.valueLp_ae 0 r (family r A t) (family_smooth A hA t)

theorem curvature_ae (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) (r t : ℝ) :
    curvature A hA r t =ᵐ[domainMeasure (ball (0 : Domain) r)] Gauge.SmoothConnectionGauge.curvatureField (family r A t) :=
  Gauge.SmoothConnectionGauge.curvatureLp_ae 0 r (family r A t) (family_smooth A hA t)

theorem norm_curvature_sq (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) (r t : ℝ) :
    ‖curvature A hA r t‖^2 = 2*Gauge.CurvatureDilation.energy (family r A t) 0 r :=
  Gauge.SmoothConnectionGauge.norm_curvatureLp_sq 0 r (family r A t) (family_smooth A hA t)

@[simp] theorem value_zero (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) (r : ℝ) : value A hA r 0=0 := by
  apply Lp.ext
  filter_upwards [value_ae A hA r 0,Lp.coeFn_zero (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r))]
    with x hv hz
  rw [hv,hz,family_zero]
  ext i
  rfl

@[simp] theorem curvature_zero (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) (r : ℝ) : curvature A hA r 0=0 := by
  apply norm_eq_zero.mp
  have h := norm_curvature_sq A hA r 0
  rw [family_zero,Gauge.CurvatureDilation.energy_zero,mul_zero] at h
  nlinarith [norm_nonneg (curvature A hA r 0)]

theorem norm_curvature_eq_dilation (G : ClosedMatrixGroup rank) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (hLie : ∀ x i, A x i ∈ G.lie) (r t : ℝ) :
    ‖curvature A hA r t‖ =
      ‖Gauge.DilationCoulombData.curvature A (fun i => (hA i).of_le (by simp)) 0 r t‖ := by
  have he : Gauge.CurvatureDilation.energy (family r A t) 0 r =
      Gauge.CurvatureDilation.energy (dilation A t) 0 r := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => BoundaryGaugePreparation.prepared_energyDensity G (dilation A t)
      (dilation_smooth A hA t) (dilation_mem_lie G A hLie t) x
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_curvature_sq,Gauge.DilationCoulombData.norm_curvature_sq,he]
  rfl

theorem dilation_curvature_one_eq (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) (r : ℝ) :
    Gauge.DilationCoulombData.curvature A (fun i => (hA i).of_le (by simp)) 0 r 1 =
      Gauge.SmoothConnectionGauge.curvatureLp 0 r A hA := by
  apply Lp.ext
  filter_upwards [Gauge.DilationCoulombData.curvature_ae A (fun i => (hA i).of_le (by simp)) 0 r 1,
    Gauge.SmoothConnectionGauge.curvatureLp_ae 0 r A hA] with x hd hs
  rw [hd,hs,Gauge.CurvatureDilation.connection_one]
  rfl

theorem norm_curvature_le (G : ClosedMatrixGroup rank) (hr : 0 ≤ r) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (hLie : ∀ x i, A x i ∈ G.lie) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖curvature A hA r t‖≤‖Gauge.SmoothConnectionGauge.curvatureLp 0 r A hA‖ := by
  rw [norm_curvature_eq_dilation G A hA hLie]
  exact (Gauge.DilationCoulombData.norm_curvature_le A (fun i => (hA i).of_le (by simp)) 0 r hr ht).trans_eq
    (congrArg norm (dilation_curvature_one_eq A hA r))

theorem weakCurvature (hr : 0 < r) (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i)) (t : ℝ) :
    WeakExterior.WeakCurvature (ball (0 : Domain) r) (value A hA r t) (curvature A hA r t) := by
  let hs := family_smooth (r := r) A hA t
  have h := WeakConnectionSobolev.weakCurvature 0 hr
    (SmoothH1ConnectionData.values 0 (family r A t) (fun i => (hs i).of_le (by simp)))
    (SmoothH1ConnectionData.gradient 0 (family r A t) (fun i => (hs i).of_le (by simp)))
    (SmoothH1ConnectionData.weak_gradient 0 (family r A t) (fun i => (hs i).of_le (by simp)))
  change WeakExterior.WeakCurvature (ball (0 : Domain) r)
    (SmoothH1ConnectionData.valueTwo 0 (family r A t) (fun i => (hs i).of_le (by simp))) _ at h
  rw [SmoothH1ConnectionData.valueTwo_eq 0 (family r A t) hs,SmoothH1ConnectionData.curvature_eq 0 hr (family r A t) hs] at h
  exact h

end
end YangMillsUniqueness.Spatial.PreparedDilationData
