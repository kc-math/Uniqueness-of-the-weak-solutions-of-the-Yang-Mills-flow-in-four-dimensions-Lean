import YangMillsUniqueness.Spatial.ThirdNeumannSmoothLinearity
import YangMillsUniqueness.Spatial.MatrixNeumannHessianThree
import YangMillsUniqueness.Analysis.CauchyComparison

/-!
# Actual W2,3 convergence of compatible Neumann polynomial solutions

The proved matrix Hessian estimate applies to differences of the genuine
smooth zero-normal, mean-zero approximants. Their Hessians are therefore
Cauchy in L3. The already constructed lower-order L3 maps supply Cauchy
values and gradients. The full sequence is consequently Cauchy in the
actual complete canonical Neumann W2,3 domain.
-/

namespace YangMillsUniqueness.Spatial.ThirdNeumannApproximationCauchy
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare CompactSupportHodge
open ThirdNeumannApproximationSmooth ThirdNeumannApproximation ThirdNeumannApproximationRange
open ThirdNeumannSmoothLinearity
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} {f : Source rank r} (A : Approximation f)

theorem difference_mean (n m : ℕ) :
    (∫ x in ball (0 : Domain) r, (A.field n-A.field m) x) = 0 := by
  have hn := (continuous_memLp_three r (A.smooth n).continuous).integrable (by norm_num)
  have hm := (continuous_memLp_three r (A.smooth m).continuous).integrable (by norm_num)
  simp only [Pi.sub_apply]
  change (∫ x, A.field n x-A.field m x ∂domainMeasure (ball (0 : Domain) r)) = 0
  rw [integral_sub hn hm]
  change (∫ x in ball (0 : Domain) r, A.field n x)-(∫ x in ball (0 : Domain) r, A.field m x) = 0
  rw [A.mean n,A.mean m,sub_self]

theorem difference_normal (n m : ℕ) :
    ∀ x ∈ sphere (0 : Domain) r, (∑ i : Fin 4, (x-0) i • coordDeriv (A.field n-A.field m) i x) = 0 := by
  intro x hx
  simp_rw [coordDeriv_sub (A.smooth n) (A.smooth m),Pi.sub_apply,smul_sub,Finset.sum_sub_distrib,
    A.normal n x hx,A.normal m x hx,sub_self]

theorem difference_source_ae (n m : ℕ) :
    A.source n-A.source m =ᵐ[domainMeasure (ball (0 : Domain) r)]
      fun x => -SmoothNeumannHessianEstimate.laplacian (A.field n-A.field m) x := by
  filter_upwards [Lp.coeFn_sub (A.source n) (A.source m),A.source_ae n,A.source_ae m] with x hsub hn hm
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hn,hm,laplacian_sub (A.smooth n) (A.smooth m)]
  simp only [Pi.sub_apply]
  abel

theorem hessian_difference_bound (hr : 0 < r) (n m : ℕ) :
    dist (smoothHessian (r := r) (A.field n) (A.smooth n)) (smoothHessian (A.field m) (A.smooth m)) ≤
      MatrixNeumannHessianThree.constant rank*dist (A.source n) (A.source m) := by
  have h := MatrixNeumannHessianThree.norm_smoothHessian_le_forcing_sum hr (A.field n-A.field m)
    ((A.smooth n).sub (A.smooth m)) (difference_mean A n m) (difference_normal A n m)
    (A.source n-A.source m) (difference_source_ae A n m)
  rw [smoothHessian_sub (A.smooth n) (A.smooth m)] at h
  simpa only [dist_eq_norm] using h

theorem hessian_cauchy (hr : 0 < r) :
    CauchySeq (fun n => smoothHessian (r := r) (A.field n) (A.smooth n)) :=
  CauchyComparison.of_dist_le_mul (MatrixNeumannHessianThree.constant_nonneg rank)
    (hessian_difference_bound A hr) A.source_tendsto.cauchySeq

theorem domain_cauchy (hr : 0 < r)
    (hf : (∫ x, f x ∂domainMeasure (ball (0 : Domain) r)) = 0) :
    CauchySeq (domain A hr) := by
  have hv := (ThirdNeumannSmoothLinearity.value_tendsto A hr hf).cauchySeq
  have hD := (ThirdNeumannSmoothLinearity.gradient_tendsto A hr hf).cauchySeq
  have hH := hessian_cauchy A hr
  have hp := hv.prodMk (hD.prodMk hH)
  change CauchySeq (fun n => (domain A hr n).val.val) at hp
  have hi : Isometry (fun z : ThirdNeumannOperator.Space rank hr => z.val.val) :=
    isometry_subtype_coe.comp isometry_subtype_coe
  apply hi.isUniformInducing.cauchy_map_iff.mp
  simpa only [CauchySeq,Filter.map_map,Function.comp_def] using hp

theorem hessian_bound (hr : 0 < r) (n : ℕ) :
    ‖ThirdSobolevGraph.hessian (ball (0 : Domain) r) (domain A hr n).val‖ ≤
      MatrixNeumannHessianThree.constant rank*‖A.source n‖ := by
  exact MatrixNeumannHessianThree.norm_smoothHessian_le_forcing_sum hr (A.field n) (A.smooth n)
    (A.mean n) (A.normal n) (A.source n) (A.source_ae n)

end
end YangMillsUniqueness.Spatial.ThirdNeumannApproximationCauchy
