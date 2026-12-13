import YangMillsUniqueness.Spatial.ThirdSobolevGraph
import YangMillsUniqueness.Spatial.NeumannHessianOperator

/-!
# Actual smooth fields in the W2,3 graph

Smooth potentials supply genuine L3 value, gradient and Hessian classes.
Their faithful L2 images are the literal smooth derivative classes. For a
mean-zero zero-flux Neumann potential these equal the already constructed
base solution and its bounded L2 Hessian operator. No uniform L3 estimate
for these Hessians is claimed.
-/

namespace YangMillsUniqueness.Spatial.ThirdNeumannApproximationSmooth
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare CompactSupportHodge
open NeumannSmoothIdentification NeumannHessianOperator
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}

theorem continuous_memLp_three {V : Type*} [NormedAddCommGroup V]
    (r : ℝ) {f : Domain → V} (hf : Continuous f) :
    MemLp f 3 (domainMeasure (ball (0 : Domain) r)) :=
  (CoordinateCurvature.memLp_restrict_compact f hf (closedBall 0 r)
    (isCompact_closedBall 0 r) 3).mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)

def smoothValue (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    Lp (MatrixFiber rank) 3 (domainMeasure (ball (0 : Domain) r)) :=
  (continuous_memLp_three r hu.continuous).toLp u

def smoothGradient (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    Lp (CoefficientFiber rank) 3 (domainMeasure (ball (0 : Domain) r)) :=
  (continuous_memLp_three r (continuous_coordinateGradient (hu.of_le (by simp)))).toLp
    (coordinateGradient u)

def smoothRow (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (j : Fin 4) :
    Lp (CoefficientFiber rank) 3 (domainMeasure (ball (0 : Domain) r)) :=
  (continuous_memLp_three r (continuous_coordinateGradient ((SmoothNeumannHessianEstimate.coordDeriv_smooth hu j).of_le (by simp)))).toLp
    (coordinateGradient (coordDeriv u j))

def smoothHessian (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    Lp (HilbertCurvature.TensorFiber rank) 3 (domainMeasure (ball (0 : Domain) r)) :=
  HilbertArrayLp.assemble (domainMeasure (ball (0 : Domain) r)) 3 (smoothRow u hu)

theorem smoothValue_ae (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    smoothValue (r := r) u hu =ᵐ[domainMeasure (ball (0 : Domain) r)] u := MemLp.coeFn_toLp _

theorem smoothGradient_ae (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    smoothGradient (r := r) u hu =ᵐ[domainMeasure (ball (0 : Domain) r)] coordinateGradient u := MemLp.coeFn_toLp _

theorem smoothRow_ae (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (j : Fin 4) :
    smoothRow (r := r) u hu j =ᵐ[domainMeasure (ball (0 : Domain) r)] coordinateGradient (coordDeriv u j) := MemLp.coeFn_toLp _

theorem smoothHessian_ae (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    smoothHessian (r := r) u hu =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x =>
      WithLp.toLp 2 (fun j : Fin 4 => coordinateGradient (coordDeriv u j) x) := by
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball (0 : Domain) r)) 3 (smoothRow u hu),
    ae_all_iff.mpr (fun j => smoothRow_ae (r := r) u hu j)] with x hx hj
  exact hx.trans (PiLp.ext fun j => hj j)

def smoothGraph (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ThirdSobolevGraph.Space (rank := rank) (ball (0 : Domain) r) :=
  ThirdSobolevGraph.ofWeakHessian _ (smoothValue u hu) (smoothGradient u hu) (smoothHessian u hu)
    (SmoothWeakGradient.weakGradient_congr
      (SmoothWeakGradient.weakGradient_coordinateGradient (hu.of_le (by simp)) _)
      (smoothValue_ae u hu).symm (smoothGradient_ae u hu).symm) (by
        intro j
        rw [show ThirdSobolevGraph.row (ball (0 : Domain) r) j (smoothHessian u hu) = smoothRow u hu j from
          HilbertArrayLp.project_assemble _ _ _ j]
        apply SmoothWeakGradient.weakGradient_congr
          (SmoothWeakGradient.weakGradient_coordinateGradient
            ((SmoothNeumannHessianEstimate.coordDeriv_smooth hu j).of_le (by simp)) _) _ (smoothRow_ae u hu j).symm
        exact (smoothGradient_ae u hu).symm.mono fun x hx => congrArg (fun v : CoefficientFiber rank => v j) hx)

def valueTwo (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) : Value rank 0 r :=
  FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (smoothValue u hu)

def gradientTwo (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)) :=
  FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (smoothGradient u hu)

theorem valueTwo_ae (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    valueTwo (r := r) u hu =ᵐ[domainMeasure (ball (0 : Domain) r)] u :=
  (FiniteMeasureThree.lower_ae _ _).trans (smoothValue_ae u hu)

theorem gradientTwo_ae (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    gradientTwo (r := r) u hu =ᵐ[domainMeasure (ball (0 : Domain) r)] coordinateGradient u :=
  (FiniteMeasureThree.lower_ae _ _).trans (smoothGradient_ae u hu)

def energy (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hm : (∫ x in ball (0 : Domain) r, u x) = 0) :
    WeakSobolevClosed.MeanZeroSpace (rank := rank) (ball (0 : Domain) r) :=
  WeakSobolevClosed.ofWeakGradient _ (valueTwo u hu) (gradientTwo u hu)
    (SmoothWeakGradient.weakGradient_congr
      (SmoothWeakGradient.weakGradient_coordinateGradient (hu.of_le (by simp)) _)
      (valueTwo_ae u hu).symm (gradientTwo_ae u hu).symm)
    ((integral_congr_ae (valueTwo_ae u hu)).trans hm)

theorem energy_eq_baseInverse (hr : 0 < r) (u : Domain → MatrixFiber rank)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hm : (∫ x in ball (0 : Domain) r, u x) = 0)
    (hν : ∀ x ∈ sphere (0 : Domain) r, (∑ i : Fin 4, (x-0) i • coordDeriv u i x) = 0)
    (f : Value rank 0 r)
    (hf : f =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => -SmoothNeumannHessianEstimate.laplacian u x) :
    energy u hu hm = baseInverse hr f :=
  smooth_eq_baseInverse hr u hu hν _ f _ (valueTwo_ae u hu) (gradientTwo_ae u hu) hf _

theorem lower_hessian_eq_smooth (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (smoothHessian u hu) =
      SmoothNeumannHessianLp.hessian 0 r u hu := by
  apply Lp.ext
  filter_upwards [FiniteMeasureThree.lower_ae _ (smoothHessian (r := r) u hu),
    smoothHessian_ae (r := r) u hu, SmoothNeumannHessianLp.hessian_ae 0 r u hu] with x hl h3 h2
  exact hl.trans (h3.trans h2.symm)

theorem smooth_hessian_eq_operator (hr : 0 < r) (u : Domain → MatrixFiber rank)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hm : (∫ x in ball (0 : Domain) r, u x) = 0)
    (hν : ∀ x ∈ sphere (0 : Domain) r, (∑ i : Fin 4, (x-0) i • coordDeriv u i x) = 0)
    (f : Forcing rank r)
    (hf : f.val =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => -SmoothNeumannHessianEstimate.laplacian u x) :
    SmoothNeumannHessianLp.hessian 0 r u hu = hessianL hr f := by
  have he := energy_eq_baseInverse hr u hu hm hν f.val hf
  have hD : gradientTwo u hu = baseGradient hr f.val :=
    congrArg (WeakSobolevClosed.gradient (ball (0 : Domain) r)) he
  have hrows (j : Fin 4) : SmoothNeumannHessianLp.row 0 r u hu j = selectedRows hr f j := by
    apply LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball (derivativeValue hr j f)
    · have hw : WeakGradient (ball (0 : Domain) r) (fun x => baseGradient hr f.val x j)
          (SmoothNeumannHessianLp.row 0 r u hu j) := by
        rw [← hD]
        exact SmoothNeumannHessianLp.weak_row_of_gradient 0 r u hu (gradientTwo u hu) (gradientTwo_ae u hu) j
      apply SmoothWeakGradient.weakGradient_congr hw _ (EventuallyEq.refl _ _)
      exact (WeakSobolevClosed.coefficientProjection_ae (ball (0 : Domain) r) j (baseGradient hr f.val)).symm
    · exact selectedRows_weak_projection hr f j
  rw [SmoothNeumannHessianLp.hessian, hessianL_assemble]
  exact congrArg (HilbertArrayLp.assemble (domainMeasure (ball (0 : Domain) r)) 2) (funext hrows)

end
end YangMillsUniqueness.Spatial.ThirdNeumannApproximationSmooth
