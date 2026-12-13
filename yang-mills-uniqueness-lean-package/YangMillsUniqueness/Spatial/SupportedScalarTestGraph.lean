import YangMillsUniqueness.Spatial.SupportedGlobalSobolevGraph
import YangMillsUniqueness.Spatial.HilbertArrayLp

/-! Actual scalar-times-constant compact smooth tests in the supported
global H1 graph. Values, weak gradients and support are constructed from
the genuine smooth field, with their exact AE representatives. -/

namespace YangMillsUniqueness.Spatial.SupportedScalarTestGraph
noncomputable section
open MeasureTheory Geometry Set Metric Filter WithLp
open WeakCoulombAlignment
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (τ : GlobalSobolevGraph.Test) (M : MatrixFiber rank)

def derivative (x : Domain) : CoefficientFiber rank := toLp 2 (fun i : Fin 4 => testDerivative τ.fn x i • M)

theorem value_memLp : MemLp (fun x => τ.fn x • M) 2 (volume : Measure Domain) :=
  (τ.smooth.continuous.smul continuous_const).memLp_of_hasCompactSupport τ.compact.smul_right

theorem derivative_memLp : MemLp (derivative τ M) 2 (volume : Measure Domain) :=
  MemLp.of_eval_piLp (fun i : Fin 4 =>
    ((((τ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).smul continuous_const).memLp_of_hasCompactSupport
      (τ.compact.fderiv_apply ℝ (EuclideanSpace.single i 1)).smul_right))

theorem coordinateGradient_eq : BallPoincare.coordinateGradient (fun x => τ.fn x • M)=derivative τ M := by
  funext x
  apply PiLp.ext
  intro i
  rw [SmoothWeakGradient.coordinateGradient_apply,fderiv_smul_const (τ.smooth.differentiable (by simp) x) M]
  rfl

def graph : GlobalSobolevGraph.Space rank :=
  GlobalSobolevGraph.ofWeakGradient ((value_memLp τ M).toLp (fun x => τ.fn x • M))
    ((derivative_memLp τ M).toLp (derivative τ M)) (by
      have hw := SmoothWeakGradient.weakGradient_coordinateGradient
        ((τ.smooth.of_le (by simp)).smul (contDiff_const (c := M))) univ
      change WeakGradient univ (fun x => τ.fn x • M)
        (BallPoincare.coordinateGradient (fun x => τ.fn x • M)) at hw
      rw [coordinateGradient_eq τ M] at hw
      exact SmoothWeakGradient.weakGradient_congr hw
        (by simpa only [domainMeasure,Measure.restrict_univ] using (value_memLp τ M).coeFn_toLp.symm)
        (by simpa only [domainMeasure,Measure.restrict_univ] using (derivative_memLp τ M).coeFn_toLp.symm))

theorem graph_value_ae : GlobalSobolevGraph.value (graph τ M) =ᵐ[volume] fun x => τ.fn x • M :=
  (value_memLp τ M).coeFn_toLp

theorem graph_gradient_ae : GlobalSobolevGraph.gradient (graph τ M) =ᵐ[volume] derivative τ M :=
  (derivative_memLp τ M).coeFn_toLp

variable (b : Domain) (r : ℝ) (hs : tsupport τ.fn⊆ball b r)

def test : SupportedGlobalSobolevGraph.Space (rank := rank) b r := ⟨graph τ M,by
  apply (SupportedGlobalSobolevGraph.mem_space_iff b r (graph τ M)).mpr
  filter_upwards [graph_value_ae τ M] with x hx
  intro hn
  rw [hx,image_eq_zero_of_notMem_tsupport (fun ht => hn (ball_subset_closedBall (hs ht))),zero_smul]⟩

theorem value_ae : SupportedGlobalSobolevGraph.value b r (test τ M b r hs) =ᵐ[volume] fun x => τ.fn x • M :=
  graph_value_ae τ M

theorem gradient_ae : SupportedGlobalSobolevGraph.gradient b r (test τ M b r hs) =ᵐ[volume] derivative τ M :=
  graph_gradient_ae τ M

end
end YangMillsUniqueness.Spatial.SupportedScalarTestGraph
