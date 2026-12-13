import YangMillsUniqueness.Spatial.SmoothNeumannHessianEstimate
import YangMillsUniqueness.Geometry.HilbertCurvature
import YangMillsUniqueness.Spatial.WeakGradientLimit

/-!
# Actual L2 Hessians of smooth Neumann fields and weak limit construction

The smooth derivatives define genuine L2 classes on the entire ball.
Their ordered Euclidean tensor has norm controlled by the actual L2
Laplacian. Strong limits of the first derivatives and uniformly bounded
such Hessians construct genuine second weak derivatives of the limit.
No existence of a smooth Neumann approximation is assumed implicitly.
-/

namespace YangMillsUniqueness.Spatial.SmoothNeumannHessianLp
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare CompactSupportHodge CoordinateCurvature
open SmoothNeumannHessianEstimate
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ}

theorem continuous_memLp_ball {V : Type*} [NormedAddCommGroup V]
    (c : Domain) (r : ℝ) {f : Domain → V} (hf : Continuous f) : MemLp f 2 (domainMeasure (ball c r)) :=
  (memLp_restrict_compact f hf (closedBall c r) (isCompact_closedBall c r) 2).mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)

def row (c : Domain) (r : ℝ) (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (j : Fin 4) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  (continuous_memLp_ball c r (continuous_coordinateGradient ((coordDeriv_smooth hu j).of_le (by simp)))).toLp
    (coordinateGradient (coordDeriv u j))

theorem row_ae (c : Domain) (r : ℝ) (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (j : Fin 4) :
    row c r u hu j =ᵐ[domainMeasure (ball c r)] coordinateGradient (coordDeriv u j) := MemLp.coeFn_toLp _

def hessian (c : Domain) (r : ℝ) (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r)) :=
  HilbertArrayLp.assemble (domainMeasure (ball c r)) 2 (row c r u hu)

theorem hessian_ae (c : Domain) (r : ℝ) (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    hessian c r u hu =ᵐ[domainMeasure (ball c r)] fun x =>
      WithLp.toLp 2 (fun j : Fin 4 => coordinateGradient (coordDeriv u j) x) := by
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball c r)) 2 (row c r u hu),
    ae_all_iff.mpr (fun j => row_ae c r u hu j)] with x hx hj
  exact hx.trans (PiLp.ext fun j => hj j)

theorem norm_hessian_sq (c : Domain) (r : ℝ) (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ‖hessian c r u hu‖^2 = ∫ x in ball c r, gradientNormSq (gradientConnection u) x := by
  rw [HilbertArrayLp.norm_sq_eq_integral (domainMeasure (ball c r))]
  apply integral_congr_ae
  filter_upwards [hessian_ae c r u hu] with x hx
  rw [hx]
  change ‖WithLp.toLp 2 (fun j : Fin 4 => coordinateGradient (coordDeriv u j) x)‖^2 = _
  simp only [PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply, coordinateGradient, gradientNormSq,
    gradientConnection, derivativeArray]
  exact Finset.sum_comm

theorem norm_row_le (c : Domain) (r : ℝ) (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (j : Fin 4) :
    ‖row c r u hu j‖ ≤ ‖hessian c r u hu‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖row c r u hu j‖^2 ≤ ‖HilbertArrayLp.assemble (domainMeasure (ball c r)) 2 (row c r u hu)‖^2
  rw [HilbertArrayLp.norm_assemble_two_sq]
  exact Finset.single_le_sum (fun i _ => sq_nonneg ‖row c r u hu i‖) (Finset.mem_univ j)

theorem norm_hessian_le_laplacian (c : Domain) {r : ℝ} (hr : 0 < r)
    (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : ∀ x ∈ sphere c r, (∑ i : Fin 4, (x-c) i • coordDeriv u i x) = 0)
    (f : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (hf : f =ᵐ[domainMeasure (ball c r)] laplacian u) : ‖hessian c r u hu‖ ≤ ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_hessian_sq]
  have he : ‖f‖^2 = ∫ x in ball c r, ‖laplacian u x‖^2 := by
    rw [HilbertArrayLp.norm_sq_eq_integral (domainMeasure (ball c r))]
    exact integral_congr_ae (hf.mono fun x hx => congrArg (fun v : MatrixFiber rank => ‖v‖^2) hx)
  rw [he]
  exact integral_hessian_le c hr hu hν

theorem weak_row (c : Domain) (r : ℝ) (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (j : Fin 4) :
    WeakGradient (ball c r) (coordDeriv u j) (row c r u hu j) :=
  SmoothWeakGradient.weakGradient_congr
    (SmoothWeakGradient.weakGradient_coordinateGradient ((coordDeriv_smooth hu j).of_le (by simp)) _)
    (EventuallyEq.refl _ _) (row_ae c r u hu j).symm

theorem weak_row_of_gradient (c : Domain) (r : ℝ) (u : Domain → MatrixFiber rank) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hD : D =ᵐ[domainMeasure (ball c r)] coordinateGradient u) (j : Fin 4) :
    WeakGradient (ball c r) (fun x => D x j) (row c r u hu j) := by
  apply SmoothWeakGradient.weakGradient_congr (weak_row c r u hu j) _ (EventuallyEq.refl _ _)
  exact hD.symm.mono fun x hx => congrArg (fun v : CoefficientFiber rank => v j) hx

theorem exists_hessian_of_smooth_limit (c : Domain) {r : ℝ} (hr : 0 < r)
    (u : ℕ → Domain → MatrixFiber rank) (hu : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (u n))
    (hν : ∀ n x, x ∈ sphere c r → (∑ i : Fin 4, (x-c) i • coordDeriv (u n) i x) = 0)
    (Dn : ℕ → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hDn : ∀ n, Dn n =ᵐ[domainMeasure (ball c r)] coordinateGradient (u n))
    (fn : ℕ → Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (hfn : ∀ n, fn n =ᵐ[domainMeasure (ball c r)] laplacian (u n))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ n, ‖fn n‖ ≤ M)
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) (hD : Tendsto Dn atTop (𝓝 D)) :
    ∃ H : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)),
      (∀ j, WeakGradient (ball c r) (fun x => D x j) (H j) ∧ ‖H j‖ ≤ M) ∧
      ‖HilbertArrayLp.assemble (domainMeasure (ball c r)) 2 H‖ ≤ 2*M := by
  have hex (j : Fin 4) : ∃ Hj : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)),
      WeakGradient (ball c r) (fun x => D x j) Hj ∧ ‖Hj‖ ≤ M := by
    let qn := fun n => WeakSobolevClosed.coefficientProjection (ball c r) j (Dn n)
    let Hn := fun n => row c r (u n) (hu n) j
    have hw (n : ℕ) : WeakGradient (ball c r) (qn n) (Hn n) := by
      apply SmoothWeakGradient.weakGradient_congr (weak_row_of_gradient c r (u n) (hu n) (Dn n) (hDn n) j)
        _ (EventuallyEq.refl _ _)
      exact (WeakSobolevClosed.coefficientProjection_ae (ball c r) j (Dn n)).symm
    have hb (n : ℕ) : ‖Hn n‖ ≤ M := (norm_row_le c r (u n) (hu n) j).trans
      ((norm_hessian_le_laplacian c hr (u n) (hu n) (hν n) (fn n) (hfn n)).trans (hbound n))
    have hq := ((WeakSobolevClosed.coefficientProjection (ball c r) j).continuous.tendsto D).comp hD
    obtain ⟨Hj,hwj,hbj,_⟩ := WeakGradientLimit.exists_weakGradient_limit_of_sequence (ball c r) qn Hn hw hb hq
    refine ⟨Hj,?_,hbj⟩
    apply SmoothWeakGradient.weakGradient_congr hwj _ (EventuallyEq.refl _ _)
    exact WeakSobolevClosed.coefficientProjection_ae (ball c r) j D
  choose H hw hb using hex
  refine ⟨H,fun j => ⟨hw j,hb j⟩,?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [HilbertArrayLp.norm_assemble_two_sq]
  calc
    _ ≤ ∑ _j : Fin 4, M^2 := Finset.sum_le_sum fun j _ => (sq_le_sq₀ (norm_nonneg _) hM).mpr (hb j)
    _ = (2*M)^2 := by simp; ring

end
end YangMillsUniqueness.Spatial.SmoothNeumannHessianLp
