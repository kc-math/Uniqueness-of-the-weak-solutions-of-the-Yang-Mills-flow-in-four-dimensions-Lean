import YangMillsUniqueness.Spatial.NeumannSmoothIdentification
import YangMillsUniqueness.Spatial.MatrixPolynomialNeumann
import YangMillsUniqueness.Spatial.NeumannHessianStrongLimit

/-!
# Constructed full-ball H2 regularity of the actual Neumann inverse

Actual mean-zero matrix polynomial forcing approximates arbitrary
compatible L2 forcing. Polynomial Neumann solutions are identified with
the same previously constructed bounded H1 inverse. Their gradients
therefore converge strongly on the entire ball, and the proved smooth
Hessian estimate constructs second weak derivatives of that inverse.
No smooth approximation or boundary regularity is an analytic premise.
-/

namespace YangMillsUniqueness.Spatial.NeumannBoundaryH2
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakSobolevClosed NeumannSmoothIdentification
open MatrixPolynomialBallDensity CompactSupportHodge BallPoincare
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}

theorem exists_hessian (hr : 0 < r) (f : MatrixL2 rank r)
    (hf : (∫ x, f x ∂domainMeasure (ball (0 : Domain) r)) = 0)
    :
    ∃ H : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)),
      (∀ j, WeakGradient (ball (0 : Domain) r) (fun x => baseGradient hr f x j) (H j) ∧ ‖H j‖ ≤ ‖f‖) ∧
      ‖HilbertArrayLp.assemble (domainMeasure (ball (0 : Domain) r)) 2 H‖ ≤ 2*‖f‖ := by
  have hnegmean : (∫ x, (-f) x ∂domainMeasure (ball (0 : Domain) r)) = 0 := by
    rw [integral_congr_ae (Lp.coeFn_neg f)]
    change (∫ x, -f x ∂domainMeasure (ball (0 : Domain) r)) = 0
    rw [integral_neg,hf,neg_zero]
  obtain ⟨p,hmean,hp⟩ := exists_mean_zero_polynomial_sequence rank hr (-f) hnegmean
  let fn : ℕ → MatrixL2 rank r := fun n => polynomialL2 rank r (p n)
  have hfnlim : Tendsto (fun n => -fn n) atTop (𝓝 f) := by
    simpa only [neg_neg] using hp.neg
  have hsol (n : ℕ) := MatrixPolynomialNeumann.exists_meanZero_neumann_family rank hr
    (p n) (fun k => hmean n k)
  choose P hu hΔ hν hm using hsol
  let u : ℕ → Domain → MatrixFiber rank := fun n => realizeFamily rank (P n)
  let q : ℕ → MatrixL2 rank r := fun n =>
    (SmoothNeumannHessianLp.continuous_memLp_ball 0 r (hu n).continuous).toLp (u n)
  let Dn : ℕ → Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)) := fun n =>
    (SmoothNeumannHessianLp.continuous_memLp_ball 0 r
      (continuous_coordinateGradient ((hu n).of_le (by simp)))).toLp (coordinateGradient (u n))
  have hq (n : ℕ) : q n =ᵐ[domainMeasure (ball (0 : Domain) r)] u n := MemLp.coeFn_toLp _
  have hDn (n : ℕ) : Dn n =ᵐ[domainMeasure (ball (0 : Domain) r)] coordinateGradient (u n) := MemLp.coeFn_toLp _
  have hfn (n : ℕ) : fn n =ᵐ[domainMeasure (ball (0 : Domain) r)] SmoothNeumannHessianEstimate.laplacian (u n) :=
    (polynomialL2_ae rank r (p n)).trans (Eventually.of_forall fun x => (hΔ n x).symm)
  have hnegative (n : ℕ) : -fn n =ᵐ[domainMeasure (ball (0 : Domain) r)]
      fun x => -SmoothNeumannHessianEstimate.laplacian (u n) x := by
    filter_upwards [Lp.coeFn_neg (fn n), hfn n] with x hn hx
    exact hn.trans (congrArg Neg.neg hx)
  have hqm (n : ℕ) : (∫ x, q n x ∂domainMeasure (ball (0 : Domain) r)) = 0 :=
    (integral_congr_ae (hq n)).trans (hm n)
  have hident (n : ℕ) : Dn n = baseGradient hr (-fn n) :=
    smooth_gradient_eq_baseGradient hr (u n) (hu n) (hν n) (q n) (-fn n) (Dn n)
      (hq n) (hDn n) (hnegative n) (hqm n)
  have hDlim : Tendsto Dn atTop (𝓝 (baseGradient hr f)) := by
    have he : Dn = fun n => baseGradient hr (-fn n) := funext hident
    rw [he]
    exact ((baseGradient (rank := rank) (c := (0 : Domain)) hr).continuous.tendsto f).comp hfnlim
  simpa only [norm_neg] using NeumannHessianStrongLimit.exists_hessian_of_laplacian_limit
    0 hr u hu hν Dn hDn fn hfn (baseGradient hr f) hDlim (-f) hp

theorem exists_hessian_of_full_weak_solution (hr : 0 < r) (f : MatrixL2 rank r)
    (hf : (∫ x, f x ∂domainMeasure (ball (0 : Domain) r)) = 0)
    (z : MeanZeroSpace (rank := rank) (ball (0 : Domain) r))
    (hz : ∀ w : SobolevTraceLinear.Space rank 0 r,
      inner ℝ (WeakSobolevClosed.gradient (ball (0 : Domain) r) z) (SobolevTraceLinear.graphGradient w) =
        inner ℝ f (SobolevTraceLinear.graphValue w)) :
    ∃ H : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)),
      (∀ j, WeakGradient (ball (0 : Domain) r)
        (fun x => WeakSobolevClosed.gradient (ball (0 : Domain) r) z x j) (H j) ∧ ‖H j‖ ≤ ‖f‖) ∧
      ‖HilbertArrayLp.assemble (domainMeasure (ball (0 : Domain) r)) 2 H‖ ≤ 2*‖f‖ := by
  have he : z = baseInverse hr f := unique_baseInverse hr f z hz
  rw [he]
  exact exists_hessian hr f hf

end
end YangMillsUniqueness.Spatial.NeumannBoundaryH2
