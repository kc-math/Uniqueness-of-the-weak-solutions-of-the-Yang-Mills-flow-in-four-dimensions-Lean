import YangMillsUniqueness.Spatial.ThirdNeumannApproximation
import YangMillsUniqueness.Spatial.ThirdNeumannOperator

/-!
# Dense range of the actual W2,3 Neumann operator

Every constructed polynomial approximant belongs to the mean-zero
canonical-zero-normal-trace domain, and its operator image is its actual
compatible L3 forcing. The proved forcing convergence gives dense range.
Neither closed range nor surjectivity follows without the missing uniform
L3 Hessian estimate; no such estimate is a premise here.
-/

namespace YangMillsUniqueness.Spatial.ThirdNeumannApproximationRange
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare CompactSupportHodge
open ThirdNeumannApproximationSmooth
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}

theorem negativeLaplacian_smooth_ae (u : Domain → MatrixFiber rank)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ThirdNeumannOperator.negativeLaplacian (smoothGraph (r := r) u hu) =ᵐ[domainMeasure (ball (0 : Domain) r)]
      fun x => -SmoothNeumannHessianEstimate.laplacian u x := by
  filter_upwards [ThirdNeumannOperator.negativeLaplacian_ae (smoothGraph (r := r) u hu),
    smoothHessian_ae (r := r) u hu] with x hn hH
  rw [hn]
  change -(∑ i : Fin 4, smoothHessian (r := r) u hu x i i) = _
  rw [hH]
  rfl

theorem normal_smooth_eq_zero (hr : 0 < r) (u : Domain → MatrixFiber rank)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : ∀ x ∈ sphere (0 : Domain) r, (∑ i : Fin 4, (x-0) i • coordDeriv u i x) = 0) :
    ThirdNeumannOperator.normal hr (smoothGraph u hu) = 0 := by
  rw [ThirdNeumannOperator.normal_apply]
  apply Geometry.InhomogeneousNormalBallTrace.normalTrace_eq_zero_of_divergence_pairing
    0 hr _ _ (ThirdNeumannOperator.weak_row_two (smoothGraph u hu)) _
    (ThirdNeumannOperator.divergence_eq (smoothGraph u hu))
  intro w
  rw [ThirdNeumannOperator.gradientPairing_eq, inner_neg_left, neg_neg]
  exact NeumannSmoothIdentification.smooth_variational hr u hu hν
    (ThirdNeumannOperator.gradientTwo (smoothGraph u hu)) (gradientTwo_ae u hu)
    _ ((FiniteMeasureThree.lower_ae _ _).trans (negativeLaplacian_smooth_ae u hu)) w

def smoothDomain (hr : 0 < r) (u : Domain → MatrixFiber rank)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hm : (∫ x in ball (0 : Domain) r, u x) = 0)
    (hν : ∀ x ∈ sphere (0 : Domain) r, (∑ i : Fin 4, (x-0) i • coordDeriv u i x) = 0) :
    ThirdNeumannOperator.Space rank hr :=
  ⟨smoothGraph u hu, ⟨by
      change ThirdNeumannOperator.integralL (smoothValue (r := r) u hu) = 0
      rw [ThirdNeumannOperator.integralL_apply, integral_congr_ae (smoothValue_ae u hu)]
      exact hm,
    normal_smooth_eq_zero hr u hu hν⟩⟩

variable {f : ThirdNeumannApproximation.Source rank r} (A : ThirdNeumannApproximation.Approximation f)

def domain (hr : 0 < r) (n : ℕ) : ThirdNeumannOperator.Space rank hr :=
  smoothDomain hr (A.field n) (A.smooth n) (A.mean n) (A.normal n)

def sourceForcing (n : ℕ) : ThirdNeumannOperator.Forcing rank r :=
  ⟨A.source n, by
    change ThirdNeumannOperator.integralL (A.source n) = 0
    rw [ThirdNeumannOperator.integralL_apply]
    exact A.source_mean n⟩

theorem operator_domain_eq_source (hr : 0 < r) (n : ℕ) :
    ThirdNeumannOperator.operator hr (domain A hr n) = sourceForcing A n := by
  apply Subtype.ext
  change ThirdNeumannOperator.negativeLaplacian (smoothGraph (A.field n) (A.smooth n)) = A.source n
  apply Lp.ext
  exact (negativeLaplacian_smooth_ae (A.field n) (A.smooth n)).trans (A.source_ae n).symm

theorem sourceForcing_tendsto (g : ThirdNeumannOperator.Forcing rank r)
    (hg : f = g.val) : Tendsto (sourceForcing A) atTop (𝓝 g) := by
  apply tendsto_subtype_rng.mpr
  change Tendsto A.source atTop (𝓝 g.val)
  rw [← hg]
  exact A.source_tendsto

/-- Actual Neumann polynomial solutions, not a formal range hypothesis,
give dense range on the complete compatible L3 forcing space. -/
theorem operator_denseRange (hr : 0 < r) :
    DenseRange (ThirdNeumannOperator.operator (rank := rank) hr) := by
  intro g
  have hg : (∫ x, g.val x ∂domainMeasure (ball (0 : Domain) r)) = 0 :=
    (ThirdNeumannOperator.integralL_apply g.val).symm.trans g.property
  obtain ⟨A⟩ := ThirdNeumannApproximation.nonempty_approximation hr g.val hg
  have hlim : Tendsto (fun n => ThirdNeumannOperator.operator hr (domain A hr n)) atTop (𝓝 g) := by
    have he : (fun n => ThirdNeumannOperator.operator hr (domain A hr n)) = sourceForcing A :=
      funext (operator_domain_eq_source A hr)
    rw [he]
    exact sourceForcing_tendsto A g rfl
  exact isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n =>
    subset_closure ⟨domain A hr n,rfl⟩)

end
end YangMillsUniqueness.Spatial.ThirdNeumannApproximationRange
