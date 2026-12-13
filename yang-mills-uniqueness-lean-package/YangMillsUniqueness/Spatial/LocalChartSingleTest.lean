import YangMillsUniqueness.Spatial.LocalChartCompactTestLp
import YangMillsUniqueness.Spatial.CompactSingleLieOneForm

/-! The SAME normalized scalar-times-covector test agrees with the
actual single-coefficient test when the covector has one nonzero entry.
Its values and full derivative tensor are equal as genuine Lp classes. -/

namespace YangMillsUniqueness.Spatial.LocalChartSingleTest
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment C2ChartCoefficients
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_window (w : Window2) : IsFiniteMeasure w.sourceMeasure := w.toWindow.source_finite
variable {rank : ℕ}

theorem field_eq (φ : Domain → ℝ) (l : Fin 4) (v : MatrixFiber rank) :
    (fun x => φ x • HilbertArrayLp.single l v)=CompactSingleLieOneForm.field φ l v := by
  funext x
  exact ((HilbertArrayLp.single l).map_smul (φ x) v).symm

theorem inner_single (A : CoefficientFiber rank) (l : Fin 4) (v : MatrixFiber rank) :
    inner ℝ A (HilbertArrayLp.single l v)=inner ℝ (A l) v := by
  rw [PiLp.inner_apply]
  simp only [HilbertArrayLp.single_apply,PiLp.toLp_apply,Pi.single_apply,apply_ite,inner_zero_right]
  simp

variable (w : Window2) (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
  (hc : HasCompactSupport φ) (l : Fin 4) (v : MatrixFiber rank)

theorem value_eq (p : ℝ≥0∞) [Fact (1≤p)] :
    LocalChartCompactTestLp.targetValue w φ hφ hc (HilbertArrayLp.single l v) p=
      CompactSingleLieOneForm.value φ l v hφ hc w.sourceMeasure p := by
  apply Lp.ext
  filter_upwards [LocalChartCompactTestLp.targetValue_ae w φ hφ hc (HilbertArrayLp.single l v) p,
    CompactSingleLieOneForm.value_ae φ l v hφ hc w.sourceMeasure p] with x ht hs
  rw [ht,hs]
  exact congrFun (field_eq φ l v) x

theorem derivative_eq : LocalChartCompactTestLp.targetDerivative w φ hφ hc (HilbertArrayLp.single l v)=
    CompactSingleLieOneForm.derivative φ l v hφ hc w.sourceMeasure := by
  apply Lp.ext
  filter_upwards [LocalChartCompactTestLp.targetDerivative_ae w φ hφ hc (HilbertArrayLp.single l v),
    CompactSmoothOneFormLp.derivative_ae w.sourceMeasure (CompactSingleLieOneForm.field φ l v)
      (CompactSingleLieOneForm.smooth φ l v hφ) (CompactSingleLieOneForm.compact φ l v hc)] with x ht hs
  change CompactSingleLieOneForm.derivative φ l v hφ hc w.sourceMeasure x=_ at hs
  rw [ht,hs]
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  change BallPoincare.coordinateGradient (fun y => (φ y • HilbertArrayLp.single l v) i) x j=
    fderiv ℝ (fun y => CompactSingleLieOneForm.field φ l v y i) x (EuclideanSpace.single j 1)
  rw [SmoothWeakGradient.coordinateGradient_apply]
  have he : (fun y => (φ y • HilbertArrayLp.single l v) i)=fun y => CompactSingleLieOneForm.field φ l v y i :=
    funext (fun y => congrArg (fun z : CoefficientFiber rank => z i) (congrFun (field_eq φ l v) y))
  rw [he]

end
end YangMillsUniqueness.Spatial.LocalChartSingleTest
