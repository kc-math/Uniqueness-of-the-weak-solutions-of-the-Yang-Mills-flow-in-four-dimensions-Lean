import YangMillsUniqueness.Spatial.WeakBallTraceSums

/-!
# A bounded linear boundary trace on the actual weak H1 graph

The canonical trace was constructed by full-ball smooth approximation.
Here its linearity and graph-norm bound produce an actual continuous
linear map, on the full weak graph and on its mean-zero subspace.
No boundary trace or extension theorem is supplied as an assumption.
-/

namespace YangMillsUniqueness.Spatial.SobolevTraceLinear

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakSobolevClosed WeakBallTrace BallPoincare Geometry.BallTraceEstimate
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {c : Domain} {r : ℝ}

abbrev Space (rank : ℕ) (c : Domain) (r : ℝ) := weakGraph (rank := rank) (ball c r)

def graphValue : Space rank c r →L[ℝ] Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  (valueProjection (ball c r)).comp (weakGraph (rank := rank) (ball c r)).subtypeL

def graphGradient : Space rank c r →L[ℝ] Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  (gradientProjection (ball c r)).comp (weakGraph (rank := rank) (ball c r)).subtypeL

theorem weak_gradient (z : Space rank c r) : WeakGradient (ball c r) (graphValue z) (graphGradient z) :=
  (mem_weakGraph_iff (ball c r) z.val).mp z.property

def traceValue (hr : 0 < r) (z : Space rank c r) : BoundaryL2 rank :=
  trace c hr (graphValue z) (graphGradient z) (weak_gradient z)

def smulApproximation (s : ℝ)
    {q : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))}
    {D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))}
    (A : SmoothApproximation c r q D) : SmoothApproximation c r (s • q) (s • D) where
  field n x := s • A.field n x
  value n := s • A.value n
  gradient n := s • A.gradient n
  smooth n := (A.smooth n).const_smul s
  value_ae n := by
    filter_upwards [Lp.coeFn_smul s (A.value n), A.value_ae n] with x hx hv
    rw [hx]
    change s • A.value n x = _
    rw [hv]
  gradient_ae n := by
    filter_upwards [Lp.coeFn_smul s (A.gradient n), A.gradient_ae n] with x hx hd
    rw [hx]
    change s • A.gradient n x = _
    rw [hd]
    ext i
    have hs := (((A.smooth n).differentiable (by simp) x).hasFDerivAt).const_smul s
    change s • coordinateGradient (A.field n) x i = _
    rw [SmoothWeakGradient.coordinateGradient_apply, SmoothWeakGradient.coordinateGradient_apply]
    change s • (fderiv ℝ (A.field n) x) (EuclideanSpace.single i 1) =
      (fderiv ℝ (s • A.field n) x) (EuclideanSpace.single i 1)
    rw [hs.fderiv]
    rfl
  value_tendsto := A.value_tendsto.const_smul s
  gradient_tendsto := A.gradient_tendsto.const_smul s

theorem traceValue_add (hr : 0 < r) (z w : Space rank c r) :
    traceValue hr (z+w) = traceValue hr z+traceValue hr w := by
  have hw : ∀ i : Fin 2, WeakGradient (ball c r)
      (![graphValue z, graphValue w] i) (![graphGradient z, graphGradient w] i) := by
    intro i
    fin_cases i
    · exact weak_gradient z
    · exact weak_gradient w
  have h := WeakBallTraceSums.trace_sum Finset.univ c hr
    ![graphValue z, graphValue w] ![graphGradient z, graphGradient w] hw
  change trace c hr (graphValue (z+w)) (graphGradient (z+w)) _ = _
  simp only [map_add]
  simpa [Fin.sum_univ_two, traceValue] using h

theorem traceValue_smul (hr : 0 < r) (s : ℝ) (z : Space rank c r) :
    traceValue hr (s • z) = s • traceValue hr z := by
  obtain ⟨A⟩ := nonempty_smoothApproximation c hr (graphValue z) (graphGradient z) (weak_gradient z)
  let B := smulApproximation s A
  have he (n : ℕ) : B.boundary n = s • A.boundary n := by
    apply Lp.ext
    filter_upwards [smoothTrace_coe_ae c r (B.field n) ((B.smooth n).of_le (by simp)),
      smoothTrace_coe_ae c r (A.field n) ((A.smooth n).of_le (by simp)),
      Lp.coeFn_smul s (A.boundary n)] with θ hb ha hs
    change (smoothTrace c r (B.field n) ((B.smooth n).of_le (by simp))) θ = _
    rw [hb, hs]
    change s • A.field n (c+r • θ.val) = s • A.boundary n θ
    change A.boundary n θ = A.field n (c+r • θ.val) at ha
    rw [ha]
  have hlim := (trace_isTrace c hr (graphValue z) (graphGradient z) (weak_gradient z) A).const_smul s
  have hb : Tendsto B.boundary atTop (𝓝 (traceValue hr (s • z))) := by
    apply trace_isTrace c hr (s • graphValue z) (s • graphGradient z) _ B
  exact tendsto_nhds_unique hb (hlim.congr' (Eventually.of_forall fun n => (he n).symm))

theorem norm_traceValue_le (hr : 0 < r) (z : Space rank c r) :
    ‖traceValue hr z‖ ≤ (2*traceConstant r)*‖z‖ := by
  have hv : ‖graphValue z‖ ≤ ‖z‖ := WithLp.norm_fst_le (p := 2)
    (α := Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (β := Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) z.val
  have hd : ‖graphGradient z‖ ≤ ‖z‖ := WithLp.norm_snd_le (p := 2)
    (α := Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (β := Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) z.val
  have h := trace_norm_le c hr (graphValue z) (graphGradient z) (weak_gradient z)
  have hC : 0 ≤ traceConstant r := Real.sqrt_nonneg _
  calc
    ‖traceValue hr z‖ ≤ traceConstant r*(‖graphValue z‖+‖graphGradient z‖) := h
    _ ≤ traceConstant r*(‖z‖+‖z‖) := mul_le_mul_of_nonneg_left (add_le_add hv hd) hC
    _ = (2*traceConstant r)*‖z‖ := by ring

def traceL (hr : 0 < r) : Space rank c r →L[ℝ] BoundaryL2 rank :=
  ({ toFun := traceValue hr
     map_add' := traceValue_add hr
     map_smul' := fun s z => traceValue_smul hr s z } :
    Space rank c r →ₗ[ℝ] BoundaryL2 rank).mkContinuous (2*traceConstant r) (norm_traceValue_le hr)

theorem traceL_apply (hr : 0 < r) (z : Space rank c r) : traceL hr z =
    trace c hr (graphValue z) (graphGradient z) (weak_gradient z) := rfl

def meanInclusion : MeanZeroSpace (rank := rank) (ball c r) →L[ℝ] Space rank c r :=
  (Submodule.inclusion (show meanZeroGraph (rank := rank) (ball c r) ≤ weakGraph (ball c r) from inf_le_left)).mkContinuous
    1 (fun z => by change ‖z.val‖ ≤ 1*‖z.val‖; rw [one_mul])

def meanTraceL (hr : 0 < r) : MeanZeroSpace (rank := rank) (ball c r) →L[ℝ] BoundaryL2 rank :=
  (traceL hr).comp meanInclusion

theorem meanTraceL_apply (hr : 0 < r) (z : MeanZeroSpace (rank := rank) (ball c r)) :
    meanTraceL hr z = trace c hr (value (ball c r) z) (gradient (ball c r) z)
      ((mem_meanZeroGraph_iff (ball c r) z.val).mp z.property).1 := rfl

end
end YangMillsUniqueness.Spatial.SobolevTraceLinear
