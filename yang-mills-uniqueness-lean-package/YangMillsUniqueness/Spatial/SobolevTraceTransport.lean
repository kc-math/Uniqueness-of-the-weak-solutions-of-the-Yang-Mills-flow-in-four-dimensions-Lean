import YangMillsUniqueness.Spatial.SobolevTraceLinear
import YangMillsUniqueness.Spatial.ProjectedWeakNeumann

/-!
# The actual boundary trace commutes with fixed fibre linear maps

Transport genuine smooth graph approximations through a continuous linear
matrix map, then use uniqueness of the constructed sphere trace. This
allows boundary forcing, as well as interior forcing, to respect the Lie
algebra projection in the Neumann inverse.
-/

namespace YangMillsUniqueness.Spatial.SobolevTraceTransport

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakSobolevClosed WeakBallTrace BallPoincare
open Geometry.BallTraceEstimate SobolevTraceLinear
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {c : Domain} {r : ℝ}

theorem coordinateGradient_map (P : MatrixFiber rank →L[ℝ] MatrixFiber rank)
    (f : Domain → MatrixFiber rank) (hf : ContDiff ℝ 1 f) (x : Domain) :
    coordinateGradient (fun y => P (f y)) x = mapCoefficients P (coordinateGradient f x) := by
  have hd := P.hasFDerivAt.comp x (hf.differentiable (by norm_num) x).hasFDerivAt
  ext i
  rw [mapCoefficients_apply, SmoothWeakGradient.coordinateGradient_apply,
    SmoothWeakGradient.coordinateGradient_apply]
  change (fderiv ℝ (P ∘ f) x) (EuclideanSpace.single i 1) = _
  rw [hd.fderiv]
  rfl

def mapApproximation (P : MatrixFiber rank →L[ℝ] MatrixFiber rank)
    {q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))}
    {D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))}
    (A : SmoothApproximation c r q D) : SmoothApproximation c r
      (P.compLpL 2 (domainMeasure (ball c r)) q)
      ((mapCoefficientsCLM P).compLpL 2 (domainMeasure (ball c r)) D) where
  field n x := P (A.field n x)
  value n := P.compLpL 2 (domainMeasure (ball c r)) (A.value n)
  gradient n := (mapCoefficientsCLM P).compLpL 2 (domainMeasure (ball c r)) (A.gradient n)
  smooth n := P.contDiff.comp (A.smooth n)
  value_ae n := by
    filter_upwards [P.coeFn_compLpL (A.value n), A.value_ae n] with x hx hv
    rw [hx, hv]
  gradient_ae n := by
    filter_upwards [(mapCoefficientsCLM P).coeFn_compLpL (A.gradient n), A.gradient_ae n] with x hx hd
    rw [hx, hd, coordinateGradient_map P (A.field n) ((A.smooth n).of_le (by simp))]
    rfl
  value_tendsto := ((P.compLpL 2 (domainMeasure (ball c r))).continuous.tendsto q).comp A.value_tendsto
  gradient_tendsto := (((mapCoefficientsCLM P).compLpL 2 (domainMeasure (ball c r))).continuous.tendsto D).comp A.gradient_tendsto

theorem boundary_mapApproximation (P : MatrixFiber rank →L[ℝ] MatrixFiber rank)
    {q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))}
    {D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))}
    (A : SmoothApproximation c r q D) (n : ℕ) :
    (mapApproximation P A).boundary n = P.compLpL 2 sphereMeasure (A.boundary n) := by
  apply Lp.ext
  filter_upwards [smoothTrace_coe_ae c r ((mapApproximation P A).field n)
      (((mapApproximation P A).smooth n).of_le (by simp)),
    smoothTrace_coe_ae c r (A.field n) ((A.smooth n).of_le (by simp)),
    P.coeFn_compLpL (A.boundary n)] with θ hb ha hp
  change (smoothTrace c r ((mapApproximation P A).field n) _) θ = _
  rw [hb, hp]
  change P (A.field n (c+r • θ.val)) = P (A.boundary n θ)
  change A.boundary n θ = A.field n (c+r • θ.val) at ha
  rw [ha]

theorem trace_map (hr : 0 < r) (P : MatrixFiber rank →L[ℝ] MatrixFiber rank)
    (q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hw : WeakGradient (ball c r) q D) :
    trace c hr (P.compLpL 2 (domainMeasure (ball c r)) q)
      ((mapCoefficientsCLM P).compLpL 2 (domainMeasure (ball c r)) D)
      (ProjectedWeakNeumann.weakGradient_mapLp (ball c r) P q D hw) =
      P.compLpL 2 sphereMeasure (trace c hr q D hw) := by
  obtain ⟨A⟩ := nonempty_smoothApproximation c hr q D hw
  have hlim := ((P.compLpL 2 sphereMeasure).continuous.tendsto (trace c hr q D hw)).comp
    (trace_isTrace c hr q D hw A)
  have hm := trace_isTrace c hr _ _ (ProjectedWeakNeumann.weakGradient_mapLp (ball c r) P q D hw)
    (mapApproximation P A)
  exact tendsto_nhds_unique hm (hlim.congr' (Eventually.of_forall fun n => (boundary_mapApproximation P A n).symm))

theorem meanTraceL_mapGraph (hr : 0 < r) (P : MatrixFiber rank →L[ℝ] MatrixFiber rank)
    (z : MeanZeroSpace (rank := rank) (ball c r)) :
    meanTraceL hr (ProjectedWeakNeumann.mapGraph (ball c r) P z) =
      P.compLpL 2 sphereMeasure (meanTraceL hr z) :=
  trace_map hr P _ _ ((mem_meanZeroGraph_iff (ball c r) z.val).mp z.property).1

end
end YangMillsUniqueness.Spatial.SobolevTraceTransport
