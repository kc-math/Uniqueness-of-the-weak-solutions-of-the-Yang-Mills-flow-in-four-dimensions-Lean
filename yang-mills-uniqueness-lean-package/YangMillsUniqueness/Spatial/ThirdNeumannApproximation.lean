import YangMillsUniqueness.Spatial.ThirdNeumannApproximationSmooth
import YangMillsUniqueness.Spatial.MatrixPolynomialThreeDensity
import YangMillsUniqueness.Spatial.MatrixPolynomialNeumann

/-!
# Constructed smooth Neumann approximation for compatible L3 forcing

Exactly compatible polynomial L3 forcings have genuine smooth mean-zero
zero-flux solutions. Their actual W2,3 fields have the same L2 values,
gradients and Hessians as the proved base inverse. Forcing convergence
therefore gives strong H1 and L2-Hessian convergence to that inverse.
There is no uniform L3 Hessian bound and no W2,3 assertion about the limit.
-/

namespace YangMillsUniqueness.Spatial.ThirdNeumannApproximation
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BallPoincare CompactSupportHodge
open NeumannSmoothIdentification NeumannHessianOperator ThirdNeumannApproximationSmooth
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}

abbrev Source (rank : ℕ) (r : ℝ) := MatrixPolynomialThreeDensity.MatrixL3 rank r

/-- Exact smooth Neumann solutions, with genuine L3 forcing convergence. -/
structure Approximation (f : Source rank r) where
  polynomial : ℕ → MatrixPolynomialBallDensity.Index rank → PolynomialNeumannAlgebra.Poly (Fin 4)
  field : ℕ → Domain → MatrixFiber rank
  field_eq : ∀ n, field n = MatrixPolynomialBallDensity.realizeFamily rank (polynomial n)
  smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (field n)
  normal : ∀ n x, x ∈ sphere (0 : Domain) r →
    (∑ i : Fin 4, (x-0) i • coordDeriv (field n) i x) = 0
  mean : ∀ n, (∫ x in ball (0 : Domain) r, field n x) = 0
  source : ℕ → Source rank r
  source_mean : ∀ n, (∫ x, source n x ∂domainMeasure (ball (0 : Domain) r)) = 0
  source_ae : ∀ n, source n =ᵐ[domainMeasure (ball (0 : Domain) r)]
    fun x => -SmoothNeumannHessianEstimate.laplacian (field n) x
  source_tendsto : Tendsto source atTop (𝓝 f)

theorem nonempty_approximation (hr : 0 < r) (f : Source rank r)
    (hf : (∫ x, f x ∂domainMeasure (ball (0 : Domain) r)) = 0) :
    Nonempty (Approximation f) := by
  have hneg : (∫ x, (-f) x ∂domainMeasure (ball (0 : Domain) r)) = 0 := by
    rw [integral_congr_ae (Lp.coeFn_neg f)]
    change (∫ x, -f x ∂domainMeasure (ball (0 : Domain) r)) = 0
    rw [integral_neg,hf,neg_zero]
  obtain ⟨p,hmean,hmat,hlim⟩ := MatrixPolynomialThreeDensity.exists_compatible_polynomial_sequence rank hr (-f) hneg
  have hsol (n : ℕ) := MatrixPolynomialNeumann.exists_meanZero_neumann_family rank hr
    (p n) (hmean n)
  choose P hu hΔ hν hm using hsol
  let fn : ℕ → Source rank r := fun n => MatrixPolynomialThreeDensity.polynomialL3 rank r (p n)
  refine ⟨{ polynomial := P
            field := fun n => MatrixPolynomialBallDensity.realizeFamily rank (P n)
            field_eq := fun _ => rfl
            smooth := hu
            normal := hν
            mean := hm
            source := fun n => -fn n
            source_mean := ?_
            source_ae := ?_
            source_tendsto := ?_ }⟩
  · intro n
    rw [integral_congr_ae (Lp.coeFn_neg (fn n))]
    change (∫ x, -fn n x ∂domainMeasure (ball (0 : Domain) r)) = 0
    rw [integral_neg,hmat n,neg_zero]
  · intro n
    filter_upwards [Lp.coeFn_neg (fn n), MatrixPolynomialThreeDensity.polynomialL3_ae rank r (p n)] with x hn hx
    rw [hn]
    change -(MatrixPolynomialThreeDensity.polynomialL3 rank r (p n)) x = _
    rw [hx]
    exact congrArg Neg.neg (hΔ n x).symm
  · simpa only [neg_neg] using hlim.neg

def lowerSource (f : Source rank r) : Value rank 0 r :=
  FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) f

theorem lowerSource_ae (f : Source rank r) :
    lowerSource f =ᵐ[domainMeasure (ball (0 : Domain) r)] f := FiniteMeasureThree.lower_ae _ f

theorem lowerSource_mean (f : Source rank r)
    (hf : (∫ x, f x ∂domainMeasure (ball (0 : Domain) r)) = 0) :
    (∫ x, lowerSource f x ∂domainMeasure (ball (0 : Domain) r)) = 0 :=
  (integral_congr_ae (lowerSource_ae f)).trans hf

def compatibleSource (f : Source rank r)
    (hf : (∫ x, f x ∂domainMeasure (ball (0 : Domain) r)) = 0) : Forcing rank r :=
  ⟨lowerSource f, by
    change NeumannBoundaryData.integralL _ _ = 0
    rw [NeumannBoundaryData.integralL_apply, lowerSource_mean f hf]⟩

variable {f : Source rank r} (A : Approximation f)

namespace Approximation

/-- Each actual approximant belongs to W2,3; no bound uniform in n is inserted. -/
def graph (n : ℕ) : ThirdSobolevGraph.Space (rank := rank) (ball (0 : Domain) r) :=
  smoothGraph (A.field n) (A.smooth n)

def energy (n : ℕ) : WeakSobolevClosed.MeanZeroSpace (rank := rank) (ball (0 : Domain) r) :=
  ThirdNeumannApproximationSmooth.energy (A.field n) (A.smooth n) (A.mean n)

def sourceForcing (n : ℕ) : Forcing rank r := compatibleSource (A.source n) (A.source_mean n)

theorem energy_eq_base (hr : 0 < r) (n : ℕ) :
    A.energy n = baseInverse hr (lowerSource (A.source n)) :=
  energy_eq_baseInverse hr (A.field n) (A.smooth n) (A.mean n) (A.normal n) _
    ((lowerSource_ae (A.source n)).trans (A.source_ae n))

theorem lower_source_tendsto :
    Tendsto (fun n => lowerSource (A.source n)) atTop (𝓝 (lowerSource f)) :=
  ((FiniteMeasureThree.lower (V := MatrixFiber rank) (domainMeasure (ball (0 : Domain) r))).continuous.tendsto f).comp A.source_tendsto

theorem sourceForcing_tendsto
    (hf : (∫ x, f x ∂domainMeasure (ball (0 : Domain) r)) = 0) :
    Tendsto A.sourceForcing atTop (𝓝 (compatibleSource f hf)) :=
  tendsto_subtype_rng.mpr A.lower_source_tendsto

theorem energy_tendsto (hr : 0 < r) :
    Tendsto A.energy atTop (𝓝 (baseInverse hr (lowerSource f))) := by
  have he : A.energy = fun n => baseInverse hr (lowerSource (A.source n)) := funext (A.energy_eq_base hr)
  rw [he]
  exact ((baseInverse (rank := rank) (c := (0 : Domain)) hr).continuous.tendsto (lowerSource f)).comp A.lower_source_tendsto

theorem value_tendsto (hr : 0 < r) :
    Tendsto (fun n => valueTwo (A.field n) (A.smooth n)) atTop (𝓝 (baseValue hr (lowerSource f))) :=
  ((WeakSobolevClosed.value (rank := rank) (ball (0 : Domain) r)).continuous.tendsto _).comp (A.energy_tendsto hr)

theorem gradient_tendsto (hr : 0 < r) :
    Tendsto (fun n => gradientTwo (A.field n) (A.smooth n)) atTop (𝓝 (baseGradient hr (lowerSource f))) :=
  ((WeakSobolevClosed.gradient (rank := rank) (ball (0 : Domain) r)).continuous.tendsto _).comp (A.energy_tendsto hr)

theorem hessian_eq_operator (hr : 0 < r) (n : ℕ) :
    SmoothNeumannHessianLp.hessian 0 r (A.field n) (A.smooth n) = hessianL hr (A.sourceForcing n) :=
  smooth_hessian_eq_operator hr (A.field n) (A.smooth n) (A.mean n) (A.normal n) _
    ((lowerSource_ae (A.source n)).trans (A.source_ae n))

theorem hessian_tendsto (hr : 0 < r)
    (hf : (∫ x, f x ∂domainMeasure (ball (0 : Domain) r)) = 0) :
    Tendsto (fun n => SmoothNeumannHessianLp.hessian 0 r (A.field n) (A.smooth n)) atTop
      (𝓝 (hessianL hr (compatibleSource f hf))) := by
  have he : (fun n => SmoothNeumannHessianLp.hessian 0 r (A.field n) (A.smooth n)) =
      fun n => hessianL hr (A.sourceForcing n) := funext (A.hessian_eq_operator hr)
  rw [he]
  exact ((hessianL (rank := rank) hr).continuous.tendsto _).comp (A.sourceForcing_tendsto hf)

theorem lowered_graph_hessian_tendsto (hr : 0 < r)
    (hf : (∫ x, f x ∂domainMeasure (ball (0 : Domain) r)) = 0) :
    Tendsto (fun n => FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r))
      (ThirdSobolevGraph.hessian (ball (0 : Domain) r) (A.graph n))) atTop
        (𝓝 (hessianL hr (compatibleSource f hf))) := by
  have he : (fun n => FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r))
      (ThirdSobolevGraph.hessian (ball (0 : Domain) r) (A.graph n))) =
      fun n => SmoothNeumannHessianLp.hessian 0 r (A.field n) (A.smooth n) := by
    funext n
    exact lower_hessian_eq_smooth (A.field n) (A.smooth n)
  rw [he]
  exact A.hessian_tendsto hr hf

end Approximation
end
end YangMillsUniqueness.Spatial.ThirdNeumannApproximation
